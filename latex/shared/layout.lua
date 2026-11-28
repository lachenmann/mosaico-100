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

local function wrap_table(el)
  return {pandoc.RawBlock('latex','\\begingroup\n\\footnotesize\n\\setlength{\\tabcolsep}{4pt}\n\\renewcommand{\\arraystretch}{1.15}\n'),el,pandoc.RawBlock('latex','\\endgroup')}
end
local function select_columns(el,indices,widths)
  local result=el:clone()
  local specs={}
  for i,j in ipairs(indices) do specs[i]={el.colspecs[j][1],widths[i]} end
  result.colspecs=specs
  local function reduce_rows(rows)
    for _,row in ipairs(rows) do
      local cells=pandoc.List()
      for _,j in ipairs(indices) do cells:insert(row.cells[j]) end
      row.cells=cells
    end
  end
  reduce_rows(result.head.rows)
  for _,body in ipairs(result.bodies) do reduce_rows(body.head);reduce_rows(body.body) end
  reduce_rows(result.foot.rows)
  return result
end
local function two_tables(first,second,a,b)
  local blocks=pandoc.List()
  blocks:insert(pandoc.RawBlock('latex','\\medskip\\noindent\\textbf{'..a..'}\\par'))
  blocks:extend(wrap_table(first))
  blocks:insert(pandoc.RawBlock('latex','\\medskip\\noindent\\textbf{'..b..'}\\par'))
  blocks:extend(wrap_table(second))
  return blocks
end
function Table(el)
  local header = ''
  for _,row in ipairs(el.head.rows) do
    for _,cell in ipairs(row.cells) do header=header..' '..pandoc.utils.stringify(cell.contents) end
  end
  local n=#el.colspecs
  if n==7 and (header:match('Puerta') or header:match('Immediate gate dependencies')) then
    local first=select_columns(el,{1,2,3,4,5},{0.13,0.13,0.22,0.22,0.30})
    local second=select_columns(el,{1,6,7},{0.13,0.28,0.59})
    if header:match('Puerta') then return two_tables(first,second,'Operaciones y operandos','Dependencias y comparaciones') end
    return two_tables(first,second,'Operations and operands','Dependencies and comparisons')
  elseif n==6 and header:match('SHA%-256') then
    local first=select_columns(el,{1,2,3,4,5},{0.06,0.10,0.48,0.16,0.20})
    local second=select_columns(el,{1,6},{0.10,0.90})
    if header:match('Definición') then return two_tables(first,second,'Definiciones y tamaños','Huellas SHA-256') end
    return two_tables(first,second,'Definitions and sizes','SHA-256 digests')
  end
  local widths=nil
  if n==3 and (header:match('Hilos del JSON') or header:match('JSON wires')) then widths={0.08,0.15,0.77}
  elseif n==4 and (header:match('Coordenada') or header:match('Coordinate')) then widths={0.14,0.07,0.13,0.66}
  elseif n==3 and (header:match('Hipótesis') or header:match('Hypotheses')) then widths={0.23,0.29,0.48}
  elseif n==2 then widths={0.32,0.68}
  end
  if widths then for i,w in ipairs(widths) do el.colspecs[i][2]=w end end
  return wrap_table(el)
end
