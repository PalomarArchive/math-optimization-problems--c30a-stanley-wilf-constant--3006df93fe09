module

public import C30aV2.CertQ512Cfg

@[expose] public section

namespace Av1324C30aUB

private theorem sh_06_0 : certQ512.checkPRange 5 302 = true := by
  decide +kernel
private theorem sh_06_1 : certQ512.checkPRange 5 307 = true := by
  decide +kernel
private theorem sh_06_2 : certQ512.checkPRange 5 312 = true := by
  decide +kernel
private theorem sh_06_3 : certQ512.checkPRange 5 317 = true := by
  decide +kernel
private theorem sh_06_4 : certQ512.checkPRange 6 322 = true := by
  decide +kernel
private theorem sh_06_5 : certQ512.checkPRange 6 328 = true := by
  decide +kernel
private theorem sh_06_6 : certQ512.checkPRange 6 334 = true := by
  decide +kernel
private theorem sh_06_7 : certQ512.checkPRange 6 340 = true := by
  decide +kernel
private theorem sh_06_8 : certQ512.checkPRange 6 346 = true := by
  decide +kernel
private theorem sh_06_9 : certQ512.checkPRange 6 352 = true := by
  decide +kernel
private theorem sh_06_10 : certQ512.checkPRange 6 358 = true := by
  decide +kernel
private theorem sh_06_11 : certQ512.checkPRange 6 364 = true := by
  decide +kernel
private theorem sh_06_12 : certQ512.checkPRange 7 370 = true := by
  decide +kernel
private theorem sh_06_13 : certQ512.checkPRange 7 377 = true := by
  decide +kernel
private theorem sh_06_14 : certQ512.checkPRange 1 384 = true := by
  decide +kernel

theorem certQ512_shard_06 (p : Nat) (hp0 : 302 ≤ p) (hp1 : p < 385) :
    (∀ q, p ≤ q → q < certQ512.Q → certQ512.checkStateFalse p q = true) ∧
    (∀ q, q < certQ512.Q → certQ512.headBit q = true → certQ512.checkStateTrue p q = true) := by
  have _ := hp0
  have _ := hp1
  if hs0 : p < 307 then
    exact certQ512.checkPRange_sound 5 302 sh_06_0 p hp0 (by omega)
  else
    if hs1 : p < 312 then
      exact certQ512.checkPRange_sound 5 307 sh_06_1 p (by omega) (by omega)
    else
      if hs2 : p < 317 then
        exact certQ512.checkPRange_sound 5 312 sh_06_2 p (by omega) (by omega)
      else
        if hs3 : p < 322 then
          exact certQ512.checkPRange_sound 5 317 sh_06_3 p (by omega) (by omega)
        else
          if hs4 : p < 328 then
            exact certQ512.checkPRange_sound 6 322 sh_06_4 p (by omega) (by omega)
          else
            if hs5 : p < 334 then
              exact certQ512.checkPRange_sound 6 328 sh_06_5 p (by omega) (by omega)
            else
              if hs6 : p < 340 then
                exact certQ512.checkPRange_sound 6 334 sh_06_6 p (by omega) (by omega)
              else
                if hs7 : p < 346 then
                  exact certQ512.checkPRange_sound 6 340 sh_06_7 p (by omega) (by omega)
                else
                  if hs8 : p < 352 then
                    exact certQ512.checkPRange_sound 6 346 sh_06_8 p (by omega) (by omega)
                  else
                    if hs9 : p < 358 then
                      exact certQ512.checkPRange_sound 6 352 sh_06_9 p (by omega) (by omega)
                    else
                      if hs10 : p < 364 then
                        exact certQ512.checkPRange_sound 6 358 sh_06_10 p (by omega) (by omega)
                      else
                        if hs11 : p < 370 then
                          exact certQ512.checkPRange_sound 6 364 sh_06_11 p (by omega) (by omega)
                        else
                          if hs12 : p < 377 then
                            exact certQ512.checkPRange_sound 7 370 sh_06_12 p (by omega) (by omega)
                          else
                            if hs13 : p < 384 then
                              exact certQ512.checkPRange_sound 7 377 sh_06_13 p (by omega) (by omega)
                            else
                              exact certQ512.checkPRange_sound 1 384 sh_06_14 p (by omega) (by omega)

end Av1324C30aUB
