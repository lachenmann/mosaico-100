import Circuito
import B4DAG

namespace H100.Circuito.Sufijo
open H100.Circuito H100.B4

noncomputable abbrev W (σ : String → Int) (i : Nat) := valor json σ i
def fila (σ : String → Int) (i : Nat) : Prop :=
  W σ (salidasJSON.leer i).1 = W σ (salidasJSON.leer i).2

private theorem lee (σ : String → Int) (i a b : Nat) (h : salidasJSON.leer i = (a,b)) :
    fila σ i ↔ W σ a = W σ b := by simp [fila, h]

private theorem operacion (σ : String → Int) (i : Nat) (n : Nodo) (h : json i = n) :
    W σ i = n.eval σ (W σ) := by
  exact h ▸ valor_ec json σ i (json_ordenado i)

/- Todas las instancias siguientes prueban por reducción la lectura de la fila
   o puerta literal. Ninguna consulta despliega las expresiones de L ni P. -/

private theorem g596 (σ : String → Int) : W σ 596 = 1 :=
  operacion σ 596 (.cte 1) (by rfl)
private theorem g597 (σ : String → Int) : W σ 597 = 2 :=
  operacion σ 597 (.cte 2) (by rfl)
private theorem g3275 (σ : String → Int) : W σ 3275 = W σ 3098 + W σ 3274 :=
  operacion σ 3275 (.suma 3098 3274) (by rfl)
private theorem g3276 (σ : String → Int) : W σ 3276 = W σ 596 + W σ 3275 :=
  operacion σ 3276 (.suma 596 3275) (by rfl)
private theorem g3277 (σ : String → Int) : W σ 3277 = W σ 524 * W σ 524 :=
  operacion σ 3277 (.prod 524 524) (by rfl)
private theorem g3278 (σ : String → Int) : W σ 3278 = W σ 3277 - W σ 596 :=
  operacion σ 3278 (.resta 3277 596) (by rfl)
private theorem g3279 (σ : String → Int) : W σ 3279 = W σ 525 * W σ 525 :=
  operacion σ 3279 (.prod 525 525) (by rfl)
private theorem g3280 (σ : String → Int) : W σ 3280 = W σ 3278 * W σ 3279 :=
  operacion σ 3280 (.prod 3278 3279) (by rfl)
private theorem g3281 (σ : String → Int) : W σ 3281 = W σ 596 + W σ 3280 :=
  operacion σ 3281 (.suma 596 3280) (by rfl)
private theorem g3282 (σ : String → Int) : W σ 3282 = W σ 526 * W σ 526 :=
  operacion σ 3282 (.prod 526 526) (by rfl)
private theorem g3283 (σ : String → Int) : W σ 3283 = W σ 527 * W σ 527 :=
  operacion σ 3283 (.prod 527 527) (by rfl)
private theorem g3284 (σ : String → Int) : W σ 3284 = W σ 3278 * W σ 3283 :=
  operacion σ 3284 (.prod 3278 3283) (by rfl)
private theorem g3285 (σ : String → Int) : W σ 3285 = W σ 596 + W σ 3284 :=
  operacion σ 3285 (.suma 596 3284) (by rfl)
private theorem g3286 (σ : String → Int) : W σ 3286 = W σ 528 * W σ 528 :=
  operacion σ 3286 (.prod 528 528) (by rfl)
private theorem g3287 (σ : String → Int) : W σ 3287 = W σ 529 * W σ 529 :=
  operacion σ 3287 (.prod 529 529) (by rfl)
private theorem g3288 (σ : String → Int) : W σ 3288 = W σ 3287 - W σ 596 :=
  operacion σ 3288 (.resta 3287 596) (by rfl)
private theorem g3289 (σ : String → Int) : W σ 3289 = W σ 530 * W σ 530 :=
  operacion σ 3289 (.prod 530 530) (by rfl)
private theorem g3290 (σ : String → Int) : W σ 3290 = W σ 3288 * W σ 3289 :=
  operacion σ 3290 (.prod 3288 3289) (by rfl)
private theorem g3291 (σ : String → Int) : W σ 3291 = W σ 596 + W σ 3290 :=
  operacion σ 3291 (.suma 596 3290) (by rfl)
private theorem g3292 (σ : String → Int) : W σ 3292 = W σ 531 * W σ 531 :=
  operacion σ 3292 (.prod 531 531) (by rfl)
private theorem g3293 (σ : String → Int) : W σ 3293 = W σ 525 * W σ 597 :=
  operacion σ 3293 (.prod 525 597) (by rfl)
private theorem g3294 (σ : String → Int) : W σ 3294 = W σ 525 * W σ 3293 :=
  operacion σ 3294 (.prod 525 3293) (by rfl)
private theorem g3295 (σ : String → Int) : W σ 3295 = W σ 532 * W σ 3294 :=
  operacion σ 3295 (.prod 532 3294) (by rfl)
private theorem g3296 (σ : String → Int) : W σ 3296 = W σ 533 * W σ 528 :=
  operacion σ 3296 (.prod 533 528) (by rfl)
private theorem g3297 (σ : String → Int) : W σ 3297 = W σ 524 + W σ 3296 :=
  operacion σ 3297 (.suma 524 3296) (by rfl)
private theorem g3298 (σ : String → Int) : W σ 3298 = W σ 534 * W σ 3293 :=
  operacion σ 3298 (.prod 534 3293) (by rfl)
private theorem g3299 (σ : String → Int) : W σ 3299 = W σ 596 + W σ 3298 :=
  operacion σ 3299 (.suma 596 3298) (by rfl)
private theorem g3300 (σ : String → Int) : W σ 3300 = W σ 535 * W σ 528 :=
  operacion σ 3300 (.prod 535 528) (by rfl)
private theorem g3301 (σ : String → Int) : W σ 3301 = W σ 525 + W σ 3300 :=
  operacion σ 3301 (.suma 525 3300) (by rfl)
private theorem g3302 (σ : String → Int) : W σ 3302 = W σ 536 * W σ 3293 :=
  operacion σ 3302 (.prod 536 3293) (by rfl)
private theorem g3303 (σ : String → Int) : W σ 3303 = W σ 3276 + W σ 3302 :=
  operacion σ 3303 (.suma 3276 3302) (by rfl)
private theorem g3304 (σ : String → Int) : W σ 3304 = W σ 525 - W σ 3276 :=
  operacion σ 3304 (.resta 525 3276) (by rfl)
private theorem g3305 (σ : String → Int) : W σ 3305 = W σ 596 + W σ 3304 :=
  operacion σ 3305 (.suma 596 3304) (by rfl)
private theorem g3306 (σ : String → Int) : W σ 3306 = W σ 597 * W σ 3276 :=
  operacion σ 3306 (.prod 597 3276) (by rfl)
private theorem g3307 (σ : String → Int) : W σ 3307 = W σ 596 + W σ 3306 :=
  operacion σ 3307 (.suma 596 3306) (by rfl)
private theorem g3308 (σ : String → Int) : W σ 3308 = W σ 3307 * W σ 3307 :=
  operacion σ 3308 (.prod 3307 3307) (by rfl)
private theorem g3309 (σ : String → Int) : W σ 3309 = W σ 3308 - W σ 596 :=
  operacion σ 3309 (.resta 3308 596) (by rfl)
private theorem g3310 (σ : String → Int) : W σ 3310 = W σ 537 * W σ 537 :=
  operacion σ 3310 (.prod 537 537) (by rfl)
private theorem g3311 (σ : String → Int) : W σ 3311 = W σ 3309 * W σ 3310 :=
  operacion σ 3311 (.prod 3309 3310) (by rfl)
private theorem g3312 (σ : String → Int) : W σ 3312 = W σ 596 + W σ 3311 :=
  operacion σ 3312 (.suma 596 3311) (by rfl)
private theorem g3313 (σ : String → Int) : W σ 3313 = W σ 538 * W σ 538 :=
  operacion σ 3313 (.prod 538 538) (by rfl)
private theorem g3314 (σ : String → Int) : W σ 3314 = W σ 539 * W σ 3276 :=
  operacion σ 3314 (.prod 539 3276) (by rfl)
private theorem g3315 (σ : String → Int) : W σ 3315 = W σ 597 * W σ 597 :=
  operacion σ 3315 (.prod 597 597) (by rfl)
private theorem g3316 (σ : String → Int) : W σ 3316 = W σ 524 * W σ 3315 :=
  operacion σ 3316 (.prod 524 3315) (by rfl)
private theorem g3317 (σ : String → Int) : W σ 3317 = W σ 3316 - W σ 3315 :=
  operacion σ 3317 (.resta 3316 3315) (by rfl)
private theorem g3318 (σ : String → Int) : W σ 3318 = W σ 3317 - W σ 596 :=
  operacion σ 3318 (.resta 3317 596) (by rfl)
private theorem g3319 (σ : String → Int) : W σ 3319 = W σ 3318 - W σ 538 :=
  operacion σ 3319 (.resta 3318 538) (by rfl)
private theorem g3320 (σ : String → Int) : W σ 3320 = W σ 3318 - W σ 523 :=
  operacion σ 3320 (.resta 3318 523) (by rfl)
private theorem g3321 (σ : String → Int) : W σ 3321 = W σ 597 - W σ 524 :=
  operacion σ 3321 (.resta 597 524) (by rfl)
private theorem g3322 (σ : String → Int) : W σ 3322 = W σ 525 * W σ 3321 :=
  operacion σ 3322 (.prod 525 3321) (by rfl)
private theorem g3323 (σ : String → Int) : W σ 3323 = W σ 526 + W σ 3322 :=
  operacion σ 3323 (.suma 526 3322) (by rfl)
private theorem g3324 (σ : String → Int) : W σ 3324 = W σ 3323 - W σ 523 :=
  operacion σ 3324 (.resta 3323 523) (by rfl)
private theorem g3325 (σ : String → Int) : W σ 3325 = W σ 540 - W σ 541 :=
  operacion σ 3325 (.resta 540 541) (by rfl)
private theorem g3326 (σ : String → Int) : W σ 3326 = W σ 3318 * W σ 3325 :=
  operacion σ 3326 (.prod 3318 3325) (by rfl)
private theorem g3327 (σ : String → Int) : W σ 3327 = W σ 523 + W σ 596 :=
  operacion σ 3327 (.suma 523 596) (by rfl)
private theorem g3328 (σ : String → Int) : W σ 3328 = W σ 545 * W σ 3327 :=
  operacion σ 3328 (.prod 545 3327) (by rfl)
private theorem g3329 (σ : String → Int) : W σ 3329 = W σ 547 * W σ 547 :=
  operacion σ 3329 (.prod 547 547) (by rfl)
private theorem g3330 (σ : String → Int) : W σ 3330 = W σ 3329 - W σ 596 :=
  operacion σ 3330 (.resta 3329 596) (by rfl)
private theorem g3331 (σ : String → Int) : W σ 3331 = W σ 548 * W σ 548 :=
  operacion σ 3331 (.prod 548 548) (by rfl)
private theorem g3332 (σ : String → Int) : W σ 3332 = W σ 3330 * W σ 3331 :=
  operacion σ 3332 (.prod 3330 3331) (by rfl)
private theorem g3333 (σ : String → Int) : W σ 3333 = W σ 596 + W σ 3332 :=
  operacion σ 3333 (.suma 596 3332) (by rfl)
private theorem g3334 (σ : String → Int) : W σ 3334 = W σ 549 * W σ 549 :=
  operacion σ 3334 (.prod 549 549) (by rfl)
private theorem g3335 (σ : String → Int) : W σ 3335 = W σ 550 * W σ 550 :=
  operacion σ 3335 (.prod 550 550) (by rfl)
private theorem g3336 (σ : String → Int) : W σ 3336 = W σ 3330 * W σ 3335 :=
  operacion σ 3336 (.prod 3330 3335) (by rfl)
private theorem g3337 (σ : String → Int) : W σ 3337 = W σ 596 + W σ 3336 :=
  operacion σ 3337 (.suma 596 3336) (by rfl)
private theorem g3338 (σ : String → Int) : W σ 3338 = W σ 551 * W σ 551 :=
  operacion σ 3338 (.prod 551 551) (by rfl)
private theorem g3339 (σ : String → Int) : W σ 3339 = W σ 552 * W σ 552 :=
  operacion σ 3339 (.prod 552 552) (by rfl)
private theorem g3340 (σ : String → Int) : W σ 3340 = W σ 3339 - W σ 596 :=
  operacion σ 3340 (.resta 3339 596) (by rfl)
private theorem g3341 (σ : String → Int) : W σ 3341 = W σ 553 * W σ 553 :=
  operacion σ 3341 (.prod 553 553) (by rfl)
private theorem g3342 (σ : String → Int) : W σ 3342 = W σ 3340 * W σ 3341 :=
  operacion σ 3342 (.prod 3340 3341) (by rfl)
private theorem g3343 (σ : String → Int) : W σ 3343 = W σ 596 + W σ 3342 :=
  operacion σ 3343 (.suma 596 3342) (by rfl)
private theorem g3344 (σ : String → Int) : W σ 3344 = W σ 554 * W σ 554 :=
  operacion σ 3344 (.prod 554 554) (by rfl)
private theorem g3345 (σ : String → Int) : W σ 3345 = W σ 548 * W σ 597 :=
  operacion σ 3345 (.prod 548 597) (by rfl)
private theorem g3346 (σ : String → Int) : W σ 3346 = W σ 548 * W σ 3345 :=
  operacion σ 3346 (.prod 548 3345) (by rfl)
private theorem g3347 (σ : String → Int) : W σ 3347 = W σ 555 * W σ 3346 :=
  operacion σ 3347 (.prod 555 3346) (by rfl)
private theorem g3348 (σ : String → Int) : W σ 3348 = W σ 556 * W σ 551 :=
  operacion σ 3348 (.prod 556 551) (by rfl)
private theorem g3349 (σ : String → Int) : W σ 3349 = W σ 547 + W σ 3348 :=
  operacion σ 3349 (.suma 547 3348) (by rfl)
private theorem g3350 (σ : String → Int) : W σ 3350 = W σ 557 * W σ 3345 :=
  operacion σ 3350 (.prod 557 3345) (by rfl)
private theorem g3351 (σ : String → Int) : W σ 3351 = W σ 596 + W σ 3350 :=
  operacion σ 3351 (.suma 596 3350) (by rfl)
private theorem g3352 (σ : String → Int) : W σ 3352 = W σ 558 * W σ 551 :=
  operacion σ 3352 (.prod 558 551) (by rfl)
private theorem g3353 (σ : String → Int) : W σ 3353 = W σ 548 + W σ 3352 :=
  operacion σ 3353 (.suma 548 3352) (by rfl)
private theorem g3354 (σ : String → Int) : W σ 3354 = W σ 559 * W σ 3345 :=
  operacion σ 3354 (.prod 559 3345) (by rfl)
private theorem g3355 (σ : String → Int) : W σ 3355 = W σ 3276 + W σ 3354 :=
  operacion σ 3355 (.suma 3276 3354) (by rfl)
private theorem g3356 (σ : String → Int) : W σ 3356 = W σ 548 - W σ 3276 :=
  operacion σ 3356 (.resta 548 3276) (by rfl)
private theorem g3357 (σ : String → Int) : W σ 3357 = W σ 596 + W σ 3356 :=
  operacion σ 3357 (.suma 596 3356) (by rfl)
private theorem g3358 (σ : String → Int) : W σ 3358 = W σ 3276 * W σ 3327 :=
  operacion σ 3358 (.prod 3276 3327) (by rfl)
private theorem g3359 (σ : String → Int) : W σ 3359 = W σ 596 + W σ 3358 :=
  operacion σ 3359 (.suma 596 3358) (by rfl)
private theorem g3360 (σ : String → Int) : W σ 3360 = W σ 3359 * W σ 3359 :=
  operacion σ 3360 (.prod 3359 3359) (by rfl)
private theorem g3361 (σ : String → Int) : W σ 3361 = W σ 3360 - W σ 596 :=
  operacion σ 3361 (.resta 3360 596) (by rfl)
private theorem g3362 (σ : String → Int) : W σ 3362 = W σ 560 * W σ 560 :=
  operacion σ 3362 (.prod 560 560) (by rfl)
private theorem g3363 (σ : String → Int) : W σ 3363 = W σ 3361 * W σ 3362 :=
  operacion σ 3363 (.prod 3361 3362) (by rfl)
private theorem g3364 (σ : String → Int) : W σ 3364 = W σ 596 + W σ 3363 :=
  operacion σ 3364 (.suma 596 3363) (by rfl)
private theorem g3365 (σ : String → Int) : W σ 3365 = W σ 561 * W σ 561 :=
  operacion σ 3365 (.prod 561 561) (by rfl)
private theorem g3366 (σ : String → Int) : W σ 3366 = W σ 562 * W σ 3276 :=
  operacion σ 3366 (.prod 562 3276) (by rfl)
private theorem g3367 (σ : String → Int) : W σ 3367 = W σ 3327 * W σ 3327 :=
  operacion σ 3367 (.prod 3327 3327) (by rfl)
private theorem g3368 (σ : String → Int) : W σ 3368 = W σ 597 * W σ 3327 :=
  operacion σ 3368 (.prod 597 3327) (by rfl)
private theorem g3369 (σ : String → Int) : W σ 3369 = W σ 547 * W σ 3368 :=
  operacion σ 3369 (.prod 547 3368) (by rfl)
private theorem g3370 (σ : String → Int) : W σ 3370 = W σ 3369 - W σ 3367 :=
  operacion σ 3370 (.resta 3369 3367) (by rfl)
private theorem g3371 (σ : String → Int) : W σ 3371 = W σ 3370 - W σ 596 :=
  operacion σ 3371 (.resta 3370 596) (by rfl)
private theorem g3372 (σ : String → Int) : W σ 3372 = W σ 3371 - W σ 561 :=
  operacion σ 3372 (.resta 3371 561) (by rfl)
private theorem g3373 (σ : String → Int) : W σ 3373 = W σ 3371 - W σ 3328 :=
  operacion σ 3373 (.resta 3371 3328) (by rfl)
private theorem g3374 (σ : String → Int) : W σ 3374 = W σ 3327 - W σ 547 :=
  operacion σ 3374 (.resta 3327 547) (by rfl)
private theorem g3375 (σ : String → Int) : W σ 3375 = W σ 548 * W σ 3374 :=
  operacion σ 3375 (.prod 548 3374) (by rfl)
private theorem g3376 (σ : String → Int) : W σ 3376 = W σ 549 + W σ 3375 :=
  operacion σ 3376 (.suma 549 3375) (by rfl)
private theorem g3377 (σ : String → Int) : W σ 3377 = W σ 3376 - W σ 3328 :=
  operacion σ 3377 (.resta 3376 3328) (by rfl)
private theorem g3378 (σ : String → Int) : W σ 3378 = W σ 563 - W σ 564 :=
  operacion σ 3378 (.resta 563 564) (by rfl)
private theorem g3379 (σ : String → Int) : W σ 3379 = W σ 3371 * W σ 3378 :=
  operacion σ 3379 (.prod 3371 3378) (by rfl)
private theorem g3380 (σ : String → Int) : W σ 3380 = W σ 596 + W σ 3098 :=
  operacion σ 3380 (.suma 596 3098) (by rfl)
private theorem g3381 (σ : String → Int) : W σ 3381 = W σ 546 * W σ 523 :=
  operacion σ 3381 (.prod 546 523) (by rfl)
private theorem g3382 (σ : String → Int) : W σ 3382 = W σ 568 * W σ 568 :=
  operacion σ 3382 (.prod 568 568) (by rfl)
private theorem g3383 (σ : String → Int) : W σ 3383 = W σ 3382 - W σ 596 :=
  operacion σ 3383 (.resta 3382 596) (by rfl)
private theorem g3384 (σ : String → Int) : W σ 3384 = W σ 569 * W σ 569 :=
  operacion σ 3384 (.prod 569 569) (by rfl)
private theorem g3385 (σ : String → Int) : W σ 3385 = W σ 3383 * W σ 3384 :=
  operacion σ 3385 (.prod 3383 3384) (by rfl)
private theorem g3386 (σ : String → Int) : W σ 3386 = W σ 596 + W σ 3385 :=
  operacion σ 3386 (.suma 596 3385) (by rfl)
private theorem g3387 (σ : String → Int) : W σ 3387 = W σ 570 * W σ 570 :=
  operacion σ 3387 (.prod 570 570) (by rfl)
private theorem g3388 (σ : String → Int) : W σ 3388 = W σ 571 * W σ 571 :=
  operacion σ 3388 (.prod 571 571) (by rfl)
private theorem g3389 (σ : String → Int) : W σ 3389 = W σ 3383 * W σ 3388 :=
  operacion σ 3389 (.prod 3383 3388) (by rfl)
private theorem g3390 (σ : String → Int) : W σ 3390 = W σ 596 + W σ 3389 :=
  operacion σ 3390 (.suma 596 3389) (by rfl)
private theorem g3391 (σ : String → Int) : W σ 3391 = W σ 572 * W σ 572 :=
  operacion σ 3391 (.prod 572 572) (by rfl)
private theorem g3392 (σ : String → Int) : W σ 3392 = W σ 573 * W σ 573 :=
  operacion σ 3392 (.prod 573 573) (by rfl)
private theorem g3393 (σ : String → Int) : W σ 3393 = W σ 3392 - W σ 596 :=
  operacion σ 3393 (.resta 3392 596) (by rfl)
private theorem g3394 (σ : String → Int) : W σ 3394 = W σ 574 * W σ 574 :=
  operacion σ 3394 (.prod 574 574) (by rfl)
private theorem g3395 (σ : String → Int) : W σ 3395 = W σ 3393 * W σ 3394 :=
  operacion σ 3395 (.prod 3393 3394) (by rfl)
private theorem g3396 (σ : String → Int) : W σ 3396 = W σ 596 + W σ 3395 :=
  operacion σ 3396 (.suma 596 3395) (by rfl)
private theorem g3397 (σ : String → Int) : W σ 3397 = W σ 575 * W σ 575 :=
  operacion σ 3397 (.prod 575 575) (by rfl)
private theorem g3398 (σ : String → Int) : W σ 3398 = W σ 569 * W σ 597 :=
  operacion σ 3398 (.prod 569 597) (by rfl)
private theorem g3399 (σ : String → Int) : W σ 3399 = W σ 569 * W σ 3398 :=
  operacion σ 3399 (.prod 569 3398) (by rfl)
private theorem g3400 (σ : String → Int) : W σ 3400 = W σ 576 * W σ 3399 :=
  operacion σ 3400 (.prod 576 3399) (by rfl)
private theorem g3401 (σ : String → Int) : W σ 3401 = W σ 577 * W σ 572 :=
  operacion σ 3401 (.prod 577 572) (by rfl)
private theorem g3402 (σ : String → Int) : W σ 3402 = W σ 568 + W σ 3401 :=
  operacion σ 3402 (.suma 568 3401) (by rfl)
private theorem g3403 (σ : String → Int) : W σ 3403 = W σ 578 * W σ 3398 :=
  operacion σ 3403 (.prod 578 3398) (by rfl)
private theorem g3404 (σ : String → Int) : W σ 3404 = W σ 596 + W σ 3403 :=
  operacion σ 3404 (.suma 596 3403) (by rfl)
private theorem g3405 (σ : String → Int) : W σ 3405 = W σ 579 * W σ 572 :=
  operacion σ 3405 (.prod 579 572) (by rfl)
private theorem g3406 (σ : String → Int) : W σ 3406 = W σ 569 + W σ 3405 :=
  operacion σ 3406 (.suma 569 3405) (by rfl)
private theorem g3407 (σ : String → Int) : W σ 3407 = W σ 580 * W σ 3398 :=
  operacion σ 3407 (.prod 580 3398) (by rfl)
private theorem g3408 (σ : String → Int) : W σ 3408 = W σ 3380 + W σ 3407 :=
  operacion σ 3408 (.suma 3380 3407) (by rfl)
private theorem g3409 (σ : String → Int) : W σ 3409 = W σ 569 - W σ 3380 :=
  operacion σ 3409 (.resta 569 3380) (by rfl)
private theorem g3410 (σ : String → Int) : W σ 3410 = W σ 596 + W σ 3409 :=
  operacion σ 3410 (.suma 596 3409) (by rfl)
private theorem g3411 (σ : String → Int) : W σ 3411 = W σ 523 * W σ 3380 :=
  operacion σ 3411 (.prod 523 3380) (by rfl)
private theorem g3412 (σ : String → Int) : W σ 3412 = W σ 596 + W σ 3411 :=
  operacion σ 3412 (.suma 596 3411) (by rfl)
private theorem g3413 (σ : String → Int) : W σ 3413 = W σ 3412 * W σ 3412 :=
  operacion σ 3413 (.prod 3412 3412) (by rfl)
private theorem g3414 (σ : String → Int) : W σ 3414 = W σ 3413 - W σ 596 :=
  operacion σ 3414 (.resta 3413 596) (by rfl)
private theorem g3415 (σ : String → Int) : W σ 3415 = W σ 581 * W σ 581 :=
  operacion σ 3415 (.prod 581 581) (by rfl)
private theorem g3416 (σ : String → Int) : W σ 3416 = W σ 3414 * W σ 3415 :=
  operacion σ 3416 (.prod 3414 3415) (by rfl)
private theorem g3417 (σ : String → Int) : W σ 3417 = W σ 596 + W σ 3416 :=
  operacion σ 3417 (.suma 596 3416) (by rfl)
private theorem g3418 (σ : String → Int) : W σ 3418 = W σ 582 * W σ 582 :=
  operacion σ 3418 (.prod 582 582) (by rfl)
private theorem g3419 (σ : String → Int) : W σ 3419 = W σ 583 * W σ 3380 :=
  operacion σ 3419 (.prod 583 3380) (by rfl)
private theorem g3420 (σ : String → Int) : W σ 3420 = W σ 523 * W σ 523 :=
  operacion σ 3420 (.prod 523 523) (by rfl)
private theorem g3421 (σ : String → Int) : W σ 3421 = W σ 523 * W σ 597 :=
  operacion σ 3421 (.prod 523 597) (by rfl)
private theorem g3422 (σ : String → Int) : W σ 3422 = W σ 568 * W σ 3421 :=
  operacion σ 3422 (.prod 568 3421) (by rfl)
private theorem g3423 (σ : String → Int) : W σ 3423 = W σ 3422 - W σ 3420 :=
  operacion σ 3423 (.resta 3422 3420) (by rfl)
private theorem g3424 (σ : String → Int) : W σ 3424 = W σ 3423 - W σ 596 :=
  operacion σ 3424 (.resta 3423 596) (by rfl)
private theorem g3425 (σ : String → Int) : W σ 3425 = W σ 3424 - W σ 582 :=
  operacion σ 3425 (.resta 3424 582) (by rfl)
private theorem g3426 (σ : String → Int) : W σ 3426 = W σ 3424 - W σ 3381 :=
  operacion σ 3426 (.resta 3424 3381) (by rfl)
private theorem g3427 (σ : String → Int) : W σ 3427 = W σ 523 - W σ 568 :=
  operacion σ 3427 (.resta 523 568) (by rfl)
private theorem g3428 (σ : String → Int) : W σ 3428 = W σ 569 * W σ 3427 :=
  operacion σ 3428 (.prod 569 3427) (by rfl)
private theorem g3429 (σ : String → Int) : W σ 3429 = W σ 570 + W σ 3428 :=
  operacion σ 3429 (.suma 570 3428) (by rfl)
private theorem g3430 (σ : String → Int) : W σ 3430 = W σ 3429 - W σ 3381 :=
  operacion σ 3430 (.resta 3429 3381) (by rfl)
private theorem g3431 (σ : String → Int) : W σ 3431 = W σ 584 - W σ 585 :=
  operacion σ 3431 (.resta 584 585) (by rfl)
private theorem g3432 (σ : String → Int) : W σ 3432 = W σ 3424 * W σ 3431 :=
  operacion σ 3432 (.prod 3424 3431) (by rfl)
private theorem g3433 (σ : String → Int) : W σ 3433 = W σ 589 - W σ 596 :=
  operacion σ 3433 (.resta 589 596) (by rfl)
private theorem g3434 (σ : String → Int) : W σ 3434 = W σ 590 - W σ 596 :=
  operacion σ 3434 (.resta 590 596) (by rfl)
private theorem g3435 (σ : String → Int) : W σ 3435 = W σ 591 - W σ 596 :=
  operacion σ 3435 (.resta 591 596) (by rfl)
private theorem g3436 (σ : String → Int) : W σ 3436 = W σ 597 * W σ 3435 :=
  operacion σ 3436 (.prod 597 3435) (by rfl)
private theorem g3437 (σ : String → Int) : W σ 3437 = W σ 596 + W σ 3436 :=
  operacion σ 3437 (.suma 596 3436) (by rfl)
private theorem g3438 (σ : String → Int) : W σ 3438 = W σ 546 - W σ 3434 :=
  operacion σ 3438 (.resta 546 3434) (by rfl)
private theorem g3439 (σ : String → Int) : W σ 3439 = W σ 523 - W σ 3437 :=
  operacion σ 3439 (.resta 523 3437) (by rfl)
private theorem g3440 (σ : String → Int) : W σ 3440 = W σ 523 * W σ 3433 :=
  operacion σ 3440 (.prod 523 3433) (by rfl)
private theorem g3441 (σ : String → Int) : W σ 3441 = W σ 3437 + W σ 3440 :=
  operacion σ 3441 (.suma 3437 3440) (by rfl)
private theorem g3442 (σ : String → Int) : W σ 3442 = W σ 546 * W σ 3441 :=
  operacion σ 3442 (.prod 546 3441) (by rfl)
private theorem g3443 (σ : String → Int) : W σ 3443 = W σ 3434 + W σ 3442 :=
  operacion σ 3443 (.suma 3434 3442) (by rfl)
private theorem g3444 (σ : String → Int) : W σ 3444 = W σ 594 * W σ 3 :=
  operacion σ 3444 (.prod 594 3) (by rfl)
private theorem f378 (σ : String → Int) : fila σ 378 ↔ W σ 3281 = W σ 3282 :=
  lee σ 378 3281 3282 (by rfl)
private theorem f379 (σ : String → Int) : fila σ 379 ↔ W σ 3285 = W σ 3286 :=
  lee σ 379 3285 3286 (by rfl)
private theorem f380 (σ : String → Int) : fila σ 380 ↔ W σ 3291 = W σ 3292 :=
  lee σ 380 3291 3292 (by rfl)
private theorem f381 (σ : String → Int) : fila σ 381 ↔ W σ 3295 = W σ 527 :=
  lee σ 381 3295 527 (by rfl)
private theorem f382 (σ : String → Int) : fila σ 382 ↔ W σ 3297 = W σ 529 :=
  lee σ 382 3297 529 (by rfl)
private theorem f383 (σ : String → Int) : fila σ 383 ↔ W σ 3299 = W σ 529 :=
  lee σ 383 3299 529 (by rfl)
private theorem f384 (σ : String → Int) : fila σ 384 ↔ W σ 3301 = W σ 530 :=
  lee σ 384 3301 530 (by rfl)
private theorem f385 (σ : String → Int) : fila σ 385 ↔ W σ 3303 = W σ 530 :=
  lee σ 385 3303 530 (by rfl)
private theorem f386 (σ : String → Int) : fila σ 386 ↔ W σ 3305 = W σ 542 :=
  lee σ 386 3305 542 (by rfl)
private theorem f387 (σ : String → Int) : fila σ 387 ↔ W σ 3312 = W σ 3313 :=
  lee σ 387 3312 3313 (by rfl)
private theorem f388 (σ : String → Int) : fila σ 388 ↔ W σ 3314 = W σ 537 :=
  lee σ 388 3314 537 (by rfl)
private theorem f389 (σ : String → Int) : fila σ 389 ↔ W σ 3319 = W σ 543 :=
  lee σ 389 3319 543 (by rfl)
private theorem f390 (σ : String → Int) : fila σ 390 ↔ W σ 3320 = W σ 544 :=
  lee σ 390 3320 544 (by rfl)
private theorem f391 (σ : String → Int) : fila σ 391 ↔ W σ 3324 = W σ 3326 :=
  lee σ 391 3324 3326 (by rfl)
private theorem f392 (σ : String → Int) : fila σ 392 ↔ W σ 3333 = W σ 3334 :=
  lee σ 392 3333 3334 (by rfl)
private theorem f393 (σ : String → Int) : fila σ 393 ↔ W σ 3337 = W σ 3338 :=
  lee σ 393 3337 3338 (by rfl)
private theorem f394 (σ : String → Int) : fila σ 394 ↔ W σ 3343 = W σ 3344 :=
  lee σ 394 3343 3344 (by rfl)
private theorem f395 (σ : String → Int) : fila σ 395 ↔ W σ 3347 = W σ 550 :=
  lee σ 395 3347 550 (by rfl)
private theorem f396 (σ : String → Int) : fila σ 396 ↔ W σ 3349 = W σ 552 :=
  lee σ 396 3349 552 (by rfl)
private theorem f397 (σ : String → Int) : fila σ 397 ↔ W σ 3351 = W σ 552 :=
  lee σ 397 3351 552 (by rfl)
private theorem f398 (σ : String → Int) : fila σ 398 ↔ W σ 3353 = W σ 553 :=
  lee σ 398 3353 553 (by rfl)
private theorem f399 (σ : String → Int) : fila σ 399 ↔ W σ 3355 = W σ 553 :=
  lee σ 399 3355 553 (by rfl)
private theorem f400 (σ : String → Int) : fila σ 400 ↔ W σ 3357 = W σ 565 :=
  lee σ 400 3357 565 (by rfl)
private theorem f401 (σ : String → Int) : fila σ 401 ↔ W σ 3364 = W σ 3365 :=
  lee σ 401 3364 3365 (by rfl)
private theorem f402 (σ : String → Int) : fila σ 402 ↔ W σ 3366 = W σ 560 :=
  lee σ 402 3366 560 (by rfl)
private theorem f403 (σ : String → Int) : fila σ 403 ↔ W σ 3372 = W σ 566 :=
  lee σ 403 3372 566 (by rfl)
private theorem f404 (σ : String → Int) : fila σ 404 ↔ W σ 3373 = W σ 567 :=
  lee σ 404 3373 567 (by rfl)
private theorem f405 (σ : String → Int) : fila σ 405 ↔ W σ 3377 = W σ 3379 :=
  lee σ 405 3377 3379 (by rfl)
private theorem f406 (σ : String → Int) : fila σ 406 ↔ W σ 3386 = W σ 3387 :=
  lee σ 406 3386 3387 (by rfl)
private theorem f407 (σ : String → Int) : fila σ 407 ↔ W σ 3390 = W σ 3391 :=
  lee σ 407 3390 3391 (by rfl)
private theorem f408 (σ : String → Int) : fila σ 408 ↔ W σ 3396 = W σ 3397 :=
  lee σ 408 3396 3397 (by rfl)
private theorem f409 (σ : String → Int) : fila σ 409 ↔ W σ 3400 = W σ 571 :=
  lee σ 409 3400 571 (by rfl)
private theorem f410 (σ : String → Int) : fila σ 410 ↔ W σ 3402 = W σ 573 :=
  lee σ 410 3402 573 (by rfl)
private theorem f411 (σ : String → Int) : fila σ 411 ↔ W σ 3404 = W σ 573 :=
  lee σ 411 3404 573 (by rfl)
private theorem f412 (σ : String → Int) : fila σ 412 ↔ W σ 3406 = W σ 574 :=
  lee σ 412 3406 574 (by rfl)
private theorem f413 (σ : String → Int) : fila σ 413 ↔ W σ 3408 = W σ 574 :=
  lee σ 413 3408 574 (by rfl)
private theorem f414 (σ : String → Int) : fila σ 414 ↔ W σ 3410 = W σ 586 :=
  lee σ 414 3410 586 (by rfl)
private theorem f415 (σ : String → Int) : fila σ 415 ↔ W σ 3417 = W σ 3418 :=
  lee σ 415 3417 3418 (by rfl)
private theorem f416 (σ : String → Int) : fila σ 416 ↔ W σ 3419 = W σ 581 :=
  lee σ 416 3419 581 (by rfl)
private theorem f417 (σ : String → Int) : fila σ 417 ↔ W σ 3425 = W σ 587 :=
  lee σ 417 3425 587 (by rfl)
private theorem f418 (σ : String → Int) : fila σ 418 ↔ W σ 3426 = W σ 588 :=
  lee σ 418 3426 588 (by rfl)
private theorem f419 (σ : String → Int) : fila σ 419 ↔ W σ 3430 = W σ 3432 :=
  lee σ 419 3430 3432 (by rfl)
private theorem f420 (σ : String → Int) : fila σ 420 ↔ W σ 3438 = W σ 592 :=
  lee σ 420 3438 592 (by rfl)
private theorem f421 (σ : String → Int) : fila σ 421 ↔ W σ 3439 = W σ 593 :=
  lee σ 421 3439 593 (by rfl)
private theorem f422 (σ : String → Int) : fila σ 422 ↔ W σ 545 = W σ 3443 :=
  lee σ 422 545 3443 (by rfl)
private theorem f423 (σ : String → Int) : fila σ 423 ↔ W σ 523 = W σ 3444 :=
  lee σ 423 523 3444 (by rfl)
noncomputable def auxB (σ : String → Int) : Aux :=
  ⟨W σ 524, W σ 526, W σ 525, W σ 528, W σ 527, W σ 529, W σ 531, W σ 530, W σ 532, W σ 533, W σ 534, W σ 535, W σ 536, W σ 542, W σ 538, W σ 537, W σ 539, W σ 543, W σ 544, W σ 540, W σ 541⟩
def filasB (σ : String → Int) : Prop :=
  fila σ 378 ∧ fila σ 379 ∧ fila σ 380 ∧ fila σ 381 ∧ fila σ 382 ∧ fila σ 383 ∧ fila σ 384 ∧ fila σ 385 ∧ fila σ 386 ∧ fila σ 387 ∧ fila σ 388 ∧ fila σ 389 ∧ fila σ 390 ∧ fila σ 391
theorem copiaB (σ : String → Int) :
    (auxB σ).positivos ∧ filasB σ ↔
    aceptaEntera 2 (W σ 523) (W σ 3098 + W σ 3274 + 1) (auxB σ) := by
  simp only [filasB,aceptaEntera,auxB,f378,f379,f380,f381,f382,f383,f384,f385,f386,f387,f388,f389,f390,f391,g3326,g3325,g3324,g3323,g3322,g3321,g3320,g3319,g3318,g3317,g3316,g3315,g3314,g3313,g3312,g3311,g3310,g3309,g3308,g3307,g3306,g3305,g3304,g3303,g3302,g3301,g3300,g3299,g3298,g3297,g3296,g3295,g3294,g3293,g3292,g3291,g3290,g3289,g3288,g3287,g3286,g3285,g3284,g3283,g3282,g3281,g3280,g3279,g3278,g3277,g3276,g3275,g596,g597]
  simp only [Int.add_left_comm, Int.add_comm,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
theorem positivasB (σ : String → Int)
    (h : ∀ i, 524 ≤ i → i < 545 → 0 < W σ i) : (auxB σ).positivos := by
  unfold auxB Aux.positivos
  repeat' constructor
  all_goals apply h <;> decide
theorem extraeB (σ : String → Int) (hs : satisface json salidasJSON σ) : filasB σ := by
  have hf (i : Nat) (hi : i < 424) : fila σ i := hs i hi
  exact ⟨hf 378 (by decide), hf 379 (by decide), hf 380 (by decide), hf 381 (by decide), hf 382 (by decide), hf 383 (by decide), hf 384 (by decide), hf 385 (by decide), hf 386 (by decide), hf 387 (by decide), hf 388 (by decide), hf 389 (by decide), hf 390 (by decide), hf 391 (by decide)⟩
noncomputable def auxH (σ : String → Int) : Aux :=
  ⟨W σ 547, W σ 549, W σ 548, W σ 551, W σ 550, W σ 552, W σ 554, W σ 553, W σ 555, W σ 556, W σ 557, W σ 558, W σ 559, W σ 565, W σ 561, W σ 560, W σ 562, W σ 566, W σ 567, W σ 563, W σ 564⟩
def filasH (σ : String → Int) : Prop :=
  fila σ 392 ∧ fila σ 393 ∧ fila σ 394 ∧ fila σ 395 ∧ fila σ 396 ∧ fila σ 397 ∧ fila σ 398 ∧ fila σ 399 ∧ fila σ 400 ∧ fila σ 401 ∧ fila σ 402 ∧ fila σ 403 ∧ fila σ 404 ∧ fila σ 405
theorem copiaH (σ : String → Int) :
    (auxH σ).positivos ∧ filasH σ ↔
    aceptaEntera (W σ 523 + 1) ((W σ 523 + 1) * W σ 545) (W σ 3098 + W σ 3274 + 1) (auxH σ) := by
  simp only [filasH,aceptaEntera,auxH,f392,f393,f394,f395,f396,f397,f398,f399,f400,f401,f402,f403,f404,f405,g3379,g3378,g3377,g3376,g3375,g3374,g3373,g3372,g3371,g3370,g3369,g3368,g3367,g3366,g3365,g3364,g3363,g3362,g3361,g3360,g3359,g3358,g3357,g3356,g3355,g3354,g3353,g3352,g3351,g3350,g3349,g3348,g3347,g3346,g3345,g3344,g3343,g3342,g3341,g3340,g3339,g3338,g3337,g3336,g3335,g3334,g3333,g3332,g3331,g3330,g3329,g3328,g3327,g3276,g3275,g596,g597]
  simp only [Int.add_left_comm, Int.add_comm,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
theorem positivasH (σ : String → Int)
    (h : ∀ i, 547 ≤ i → i < 568 → 0 < W σ i) : (auxH σ).positivos := by
  unfold auxH Aux.positivos
  repeat' constructor
  all_goals apply h <;> decide
theorem extraeH (σ : String → Int) (hs : satisface json salidasJSON σ) : filasH σ := by
  have hf (i : Nat) (hi : i < 424) : fila σ i := hs i hi
  exact ⟨hf 392 (by decide), hf 393 (by decide), hf 394 (by decide), hf 395 (by decide), hf 396 (by decide), hf 397 (by decide), hf 398 (by decide), hf 399 (by decide), hf 400 (by decide), hf 401 (by decide), hf 402 (by decide), hf 403 (by decide), hf 404 (by decide), hf 405 (by decide)⟩
noncomputable def auxV (σ : String → Int) : Aux :=
  ⟨W σ 568, W σ 570, W σ 569, W σ 572, W σ 571, W σ 573, W σ 575, W σ 574, W σ 576, W σ 577, W σ 578, W σ 579, W σ 580, W σ 586, W σ 582, W σ 581, W σ 583, W σ 587, W σ 588, W σ 584, W σ 585⟩
def filasV (σ : String → Int) : Prop :=
  fila σ 406 ∧ fila σ 407 ∧ fila σ 408 ∧ fila σ 409 ∧ fila σ 410 ∧ fila σ 411 ∧ fila σ 412 ∧ fila σ 413 ∧ fila σ 414 ∧ fila σ 415 ∧ fila σ 416 ∧ fila σ 417 ∧ fila σ 418 ∧ fila σ 419
theorem copiaV (σ : String → Int) :
    (auxV σ).positivos ∧ filasV σ ↔
    aceptaEntera (W σ 523) (W σ 523 * W σ 546) (W σ 3098 + 1) (auxV σ) := by
  simp only [filasV,aceptaEntera,auxV,f406,f407,f408,f409,f410,f411,f412,f413,f414,f415,f416,f417,f418,f419,g3432,g3431,g3430,g3429,g3428,g3427,g3426,g3425,g3424,g3423,g3422,g3421,g3420,g3419,g3418,g3417,g3416,g3415,g3414,g3413,g3412,g3411,g3410,g3409,g3408,g3407,g3406,g3405,g3404,g3403,g3402,g3401,g3400,g3399,g3398,g3397,g3396,g3395,g3394,g3393,g3392,g3391,g3390,g3389,g3388,g3387,g3386,g3385,g3384,g3383,g3382,g3381,g3380,g596,g597]
  simp only [Int.add_left_comm, Int.add_comm,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
theorem positivasV (σ : String → Int)
    (h : ∀ i, 568 ≤ i → i < 589 → 0 < W σ i) : (auxV σ).positivos := by
  unfold auxV Aux.positivos
  repeat' constructor
  all_goals apply h <;> decide
theorem extraeV (σ : String → Int) (hs : satisface json salidasJSON σ) : filasV σ := by
  have hf (i : Nat) (hi : i < 424) : fila σ i := hs i hi
  exact ⟨hf 406 (by decide), hf 407 (by decide), hf 408 (by decide), hf 409 (by decide), hf 410 (by decide), hf 411 (by decide), hf 412 (by decide), hf 413 (by decide), hf 414 (by decide), hf 415 (by decide), hf 416 (by decide), hf 417 (by decide), hf 418 (by decide), hf 419 (by decide)⟩
def finales (σ : String → Int) : Prop :=
  fila σ 420 ∧ fila σ 421 ∧ fila σ 422 ∧ fila σ 423

theorem digito (σ : String → Int) : finales σ ↔
    let q := W σ 589 - 1
    let r := W σ 590 - 1
    let s := W σ 591 - 1
    let t := 2*s+1
    let G := W σ 523
    let P := W σ 546
    P-r = W σ 592 ∧ G-t = W σ 593 ∧
    W σ 545 = P*(G*q+t)+r ∧ G = W σ 3*W σ 594 := by
  simp only [finales,f420,f421,f422,f423,g3444,g3443,g3442,g3441,g3440,
    g3439,g3438,g3437,g3436,g3435,g3434,g3433,g597,g596]
  apply Iff.of_eq
  ac_rfl

theorem potenciasConcretas (σ : String → Int) (hs : satisface json salidasJSON σ)
    (hp : ∀ i, 523 ≤ i → i < 589 → 0 < W σ i)
    (hL : 0 ≤ W σ 3098) (hP : 0 ≤ W σ 3274) :
    let L := W σ 3098
    let P := W σ 3274
    let G := W σ 523
    G = (2 : Int) ^ (L+P+1).toNat ∧
    (G+1)*W σ 545 = (G+1) ^ (L+P+1).toNat ∧
    G*W σ 546 = G ^ (L+1).toNat := by
  have hG := hp 523 (by decide) (by decide)
  have hH := hp 545 (by decide) (by decide)
  have hV := hp 546 (by decide) (by decide)
  have b := (copiaB σ).mp ⟨positivasB σ (fun i lo hi => hp i (by omega) (by omega)), extraeB σ hs⟩
  have u := (copiaH σ).mp ⟨positivasH σ (fun i lo hi => hp i (by omega) (by omega)), extraeH σ hs⟩
  have v := (copiaV σ).mp ⟨positivasV σ (fun i lo hi => hp i (by omega) (by omega)), extraeV σ hs⟩
  refine ⟨(dag_entero_iff _ _ _ (by decide) (by omega) hG).mp ⟨_, b⟩, ?_, ?_⟩
  · exact (dag_entero_iff _ _ _ (by omega) (by omega) (Int.mul_pos (by omega) hH)).mp ⟨_, u⟩
  · exact (dag_entero_iff _ _ _ hG (by omega) (Int.mul_pos hG hV)).mp ⟨_, v⟩

#print axioms copiaB
#print axioms copiaH
#print axioms copiaV
#print axioms digito
#print axioms potenciasConcretas
end H100.Circuito.Sufijo
