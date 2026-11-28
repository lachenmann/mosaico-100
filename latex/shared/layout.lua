-- Layout-only filter. Math nodes are never rewritten.
local source = os.getenv('MOSAIC_SOURCE_PATH') or ''
local namespace = os.getenv('MOSAIC_NAMESPACE') or 'main'
local ref = '62905e484f5d426767546601107607da051ffe60'
function Code(el)
  return pandoc.RawInline('latex', '\\nolinkurl{' .. el.text .. '}')
end
function CodeBlock(el)
  return pandoc.RawBlock('latex', '\\begin{Verbatim}[breaklines=true,breakanywhere=true,fontsize=\\small]\n' .. el.text .. '\n\\end{Verbatim}')
end
function Header(el)
  el.identifier = namespace .. '--' .. el.identifier
  return el
end
function Link(el)
  local target = el.target
  if target:match('^#') then
    el.target = '#' .. namespace .. '--' .. target:sub(2)
    return el
  end
  if target:match('^%a[%w+.-]*:') then return el end
  local label = pandoc.write(pandoc.Pandoc({pandoc.Plain(el.content)}), 'latex'):gsub('%s+$','')
  local supp = target:match('S([1-6])%-')
  if target:match('S4%-ROM%.md') then supp = '4' end
  if supp then return pandoc.RawInline('latex','\\hyperref[supp-s'..supp..']{'..label..'}') end
  if target:match('MOSAICO%-100%-MANUSCRI') then
    return pandoc.RawInline('latex','\\hyperref[main-start]{'..label..'}')
  end
  local path = pandoc.path.normalize(pandoc.path.join({pandoc.path.directory(source),target}))
  el.target = 'https://github.com/lachenmann/mosaico-100/blob/' .. ref .. '/' .. path
  return el
end
function Table(el)
  local header = ''
  for _,row in ipairs(el.head.rows) do
    for _,cell in ipairs(row.cells) do header=header..' '..pandoc.utils.stringify(cell.contents) end
  end
  local n = #el.colspecs
  local landscape = false
  local widths = nil
  if header:match('Puerta') or header:match('Immediate gate dependencies') then
    landscape=true; widths={0.065,0.08,0.08,0.08,0.09,0.19,0.415}
  elseif header:match('SHA%-256') and n==6 then
    landscape=true; widths={0.05,0.075,0.30,0.075,0.10,0.40}
  elseif n==3 and (header:match('Hilos del JSON') or header:match('JSON wires')) then
    widths={0.08,0.15,0.77}
  elseif n==4 and (header:match('Coordenada') or header:match('Coordinate')) then
    widths={0.14,0.07,0.13,0.66}
  elseif n==3 and (header:match('Hipótesis') or header:match('Hypotheses')) then
    widths={0.23,0.29,0.48}
  elseif n==2 then widths={0.32,0.68}
  end
  if widths and #widths==n then
    for i,w in ipairs(widths) do el.colspecs[i][2]=w end
  end
  local before='\\begingroup\n\\footnotesize\n\\setlength{\\tabcolsep}{4pt}\n\\renewcommand{\\arraystretch}{1.15}\n'
  local after='\\endgroup'
  if landscape then before='\\begin{landscape}\n'..before;after=after..'\n\\end{landscape}' end
  return {pandoc.RawBlock('latex',before),el,pandoc.RawBlock('latex',after)}
end
-- Keep an immediately preceding heading with its landscape table.
function Pandoc(doc)
  local blocks = pandoc.List()
  for _,block in ipairs(doc.blocks) do
    if block.t=='RawBlock' and block.text:match('^\\begin{landscape}') and #blocks>0 and blocks[#blocks].t=='Header' then
      local heading=blocks:remove(#blocks)
      blocks:insert(block);blocks:insert(heading)
    else blocks:insert(block) end
  end
  doc.blocks=blocks
  return doc
end
