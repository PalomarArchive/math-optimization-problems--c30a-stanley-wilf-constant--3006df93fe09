module

public import C30aV2.CertQ512Cfg

@[expose] public section

namespace Av1324C30aUB

private theorem sh_07_0 : certQ512.checkPRange 7 385 = true := by
  decide +kernel
private theorem sh_07_1 : certQ512.checkPRange 7 392 = true := by
  decide +kernel
private theorem sh_07_2 : certQ512.checkPRange 8 399 = true := by
  decide +kernel
private theorem sh_07_3 : certQ512.checkPRange 8 407 = true := by
  decide +kernel
private theorem sh_07_4 : certQ512.checkPRange 8 415 = true := by
  decide +kernel
private theorem sh_07_5 : certQ512.checkPRange 8 423 = true := by
  decide +kernel
private theorem sh_07_6 : certQ512.checkPRange 9 431 = true := by
  decide +kernel
private theorem sh_07_7 : certQ512.checkPRange 9 440 = true := by
  decide +kernel
private theorem sh_07_8 : certQ512.checkPRange 10 449 = true := by
  decide +kernel
private theorem sh_07_9 : certQ512.checkPRange 10 459 = true := by
  decide +kernel
private theorem sh_07_10 : certQ512.checkPRange 11 469 = true := by
  decide +kernel
private theorem sh_07_11 : certQ512.checkPRange 12 480 = true := by
  decide +kernel
private theorem sh_07_12 : certQ512.checkPRange 13 492 = true := by
  decide +kernel
private theorem sh_07_13 : certQ512.checkPRange 7 505 = true := by
  decide +kernel

theorem certQ512_shard_07 (p : Nat) (hp0 : 385 ≤ p) (hp1 : p < 512) :
    (∀ q, p ≤ q → q < certQ512.Q → certQ512.checkStateFalse p q = true) ∧
    (∀ q, q < certQ512.Q → certQ512.headBit q = true → certQ512.checkStateTrue p q = true) := by
  have _ := hp0
  have _ := hp1
  if hs0 : p < 392 then
    exact certQ512.checkPRange_sound 7 385 sh_07_0 p hp0 (by omega)
  else
    if hs1 : p < 399 then
      exact certQ512.checkPRange_sound 7 392 sh_07_1 p (by omega) (by omega)
    else
      if hs2 : p < 407 then
        exact certQ512.checkPRange_sound 8 399 sh_07_2 p (by omega) (by omega)
      else
        if hs3 : p < 415 then
          exact certQ512.checkPRange_sound 8 407 sh_07_3 p (by omega) (by omega)
        else
          if hs4 : p < 423 then
            exact certQ512.checkPRange_sound 8 415 sh_07_4 p (by omega) (by omega)
          else
            if hs5 : p < 431 then
              exact certQ512.checkPRange_sound 8 423 sh_07_5 p (by omega) (by omega)
            else
              if hs6 : p < 440 then
                exact certQ512.checkPRange_sound 9 431 sh_07_6 p (by omega) (by omega)
              else
                if hs7 : p < 449 then
                  exact certQ512.checkPRange_sound 9 440 sh_07_7 p (by omega) (by omega)
                else
                  if hs8 : p < 459 then
                    exact certQ512.checkPRange_sound 10 449 sh_07_8 p (by omega) (by omega)
                  else
                    if hs9 : p < 469 then
                      exact certQ512.checkPRange_sound 10 459 sh_07_9 p (by omega) (by omega)
                    else
                      if hs10 : p < 480 then
                        exact certQ512.checkPRange_sound 11 469 sh_07_10 p (by omega) (by omega)
                      else
                        if hs11 : p < 492 then
                          exact certQ512.checkPRange_sound 12 480 sh_07_11 p (by omega) (by omega)
                        else
                          if hs12 : p < 505 then
                            exact certQ512.checkPRange_sound 13 492 sh_07_12 p (by omega) (by omega)
                          else
                            exact certQ512.checkPRange_sound 7 505 sh_07_13 p (by omega) (by omega)

end Av1324C30aUB
