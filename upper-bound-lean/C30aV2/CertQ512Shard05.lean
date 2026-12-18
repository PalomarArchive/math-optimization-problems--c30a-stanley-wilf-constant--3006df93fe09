module

public import C30aV2.CertQ512Cfg

@[expose] public section

namespace Av1324C30aUB

private theorem sh_05_0 : certQ512.checkPRange 4 236 = true := by
  decide +kernel
private theorem sh_05_1 : certQ512.checkPRange 4 240 = true := by
  decide +kernel
private theorem sh_05_2 : certQ512.checkPRange 4 244 = true := by
  decide +kernel
private theorem sh_05_3 : certQ512.checkPRange 4 248 = true := by
  decide +kernel
private theorem sh_05_4 : certQ512.checkPRange 4 252 = true := by
  decide +kernel
private theorem sh_05_5 : certQ512.checkPRange 4 256 = true := by
  decide +kernel
private theorem sh_05_6 : certQ512.checkPRange 5 260 = true := by
  decide +kernel
private theorem sh_05_7 : certQ512.checkPRange 5 265 = true := by
  decide +kernel
private theorem sh_05_8 : certQ512.checkPRange 5 270 = true := by
  decide +kernel
private theorem sh_05_9 : certQ512.checkPRange 5 275 = true := by
  decide +kernel
private theorem sh_05_10 : certQ512.checkPRange 5 280 = true := by
  decide +kernel
private theorem sh_05_11 : certQ512.checkPRange 5 285 = true := by
  decide +kernel
private theorem sh_05_12 : certQ512.checkPRange 5 290 = true := by
  decide +kernel
private theorem sh_05_13 : certQ512.checkPRange 5 295 = true := by
  decide +kernel
private theorem sh_05_14 : certQ512.checkPRange 2 300 = true := by
  decide +kernel

theorem certQ512_shard_05 (p : Nat) (hp0 : 236 ≤ p) (hp1 : p < 302) :
    (∀ q, p ≤ q → q < certQ512.Q → certQ512.checkStateFalse p q = true) ∧
    (∀ q, q < certQ512.Q → certQ512.headBit q = true → certQ512.checkStateTrue p q = true) := by
  have _ := hp0
  have _ := hp1
  if hs0 : p < 240 then
    exact certQ512.checkPRange_sound 4 236 sh_05_0 p hp0 (by omega)
  else
    if hs1 : p < 244 then
      exact certQ512.checkPRange_sound 4 240 sh_05_1 p (by omega) (by omega)
    else
      if hs2 : p < 248 then
        exact certQ512.checkPRange_sound 4 244 sh_05_2 p (by omega) (by omega)
      else
        if hs3 : p < 252 then
          exact certQ512.checkPRange_sound 4 248 sh_05_3 p (by omega) (by omega)
        else
          if hs4 : p < 256 then
            exact certQ512.checkPRange_sound 4 252 sh_05_4 p (by omega) (by omega)
          else
            if hs5 : p < 260 then
              exact certQ512.checkPRange_sound 4 256 sh_05_5 p (by omega) (by omega)
            else
              if hs6 : p < 265 then
                exact certQ512.checkPRange_sound 5 260 sh_05_6 p (by omega) (by omega)
              else
                if hs7 : p < 270 then
                  exact certQ512.checkPRange_sound 5 265 sh_05_7 p (by omega) (by omega)
                else
                  if hs8 : p < 275 then
                    exact certQ512.checkPRange_sound 5 270 sh_05_8 p (by omega) (by omega)
                  else
                    if hs9 : p < 280 then
                      exact certQ512.checkPRange_sound 5 275 sh_05_9 p (by omega) (by omega)
                    else
                      if hs10 : p < 285 then
                        exact certQ512.checkPRange_sound 5 280 sh_05_10 p (by omega) (by omega)
                      else
                        if hs11 : p < 290 then
                          exact certQ512.checkPRange_sound 5 285 sh_05_11 p (by omega) (by omega)
                        else
                          if hs12 : p < 295 then
                            exact certQ512.checkPRange_sound 5 290 sh_05_12 p (by omega) (by omega)
                          else
                            if hs13 : p < 300 then
                              exact certQ512.checkPRange_sound 5 295 sh_05_13 p (by omega) (by omega)
                            else
                              exact certQ512.checkPRange_sound 2 300 sh_05_14 p (by omega) (by omega)

end Av1324C30aUB
