module

public import C30aV2.CertQ512Cfg

@[expose] public section

namespace Av1324C30aUB

private theorem sh_04_0 : certQ512.checkPRange 4 179 = true := by
  decide +kernel
private theorem sh_04_1 : certQ512.checkPRange 4 183 = true := by
  decide +kernel
private theorem sh_04_2 : certQ512.checkPRange 4 187 = true := by
  decide +kernel
private theorem sh_04_3 : certQ512.checkPRange 4 191 = true := by
  decide +kernel
private theorem sh_04_4 : certQ512.checkPRange 4 195 = true := by
  decide +kernel
private theorem sh_04_5 : certQ512.checkPRange 4 199 = true := by
  decide +kernel
private theorem sh_04_6 : certQ512.checkPRange 4 203 = true := by
  decide +kernel
private theorem sh_04_7 : certQ512.checkPRange 4 207 = true := by
  decide +kernel
private theorem sh_04_8 : certQ512.checkPRange 4 211 = true := by
  decide +kernel
private theorem sh_04_9 : certQ512.checkPRange 4 215 = true := by
  decide +kernel
private theorem sh_04_10 : certQ512.checkPRange 4 219 = true := by
  decide +kernel
private theorem sh_04_11 : certQ512.checkPRange 4 223 = true := by
  decide +kernel
private theorem sh_04_12 : certQ512.checkPRange 4 227 = true := by
  decide +kernel
private theorem sh_04_13 : certQ512.checkPRange 4 231 = true := by
  decide +kernel
private theorem sh_04_14 : certQ512.checkPRange 1 235 = true := by
  decide +kernel

theorem certQ512_shard_04 (p : Nat) (hp0 : 179 ≤ p) (hp1 : p < 236) :
    (∀ q, p ≤ q → q < certQ512.Q → certQ512.checkStateFalse p q = true) ∧
    (∀ q, q < certQ512.Q → certQ512.headBit q = true → certQ512.checkStateTrue p q = true) := by
  have _ := hp0
  have _ := hp1
  if hs0 : p < 183 then
    exact certQ512.checkPRange_sound 4 179 sh_04_0 p hp0 (by omega)
  else
    if hs1 : p < 187 then
      exact certQ512.checkPRange_sound 4 183 sh_04_1 p (by omega) (by omega)
    else
      if hs2 : p < 191 then
        exact certQ512.checkPRange_sound 4 187 sh_04_2 p (by omega) (by omega)
      else
        if hs3 : p < 195 then
          exact certQ512.checkPRange_sound 4 191 sh_04_3 p (by omega) (by omega)
        else
          if hs4 : p < 199 then
            exact certQ512.checkPRange_sound 4 195 sh_04_4 p (by omega) (by omega)
          else
            if hs5 : p < 203 then
              exact certQ512.checkPRange_sound 4 199 sh_04_5 p (by omega) (by omega)
            else
              if hs6 : p < 207 then
                exact certQ512.checkPRange_sound 4 203 sh_04_6 p (by omega) (by omega)
              else
                if hs7 : p < 211 then
                  exact certQ512.checkPRange_sound 4 207 sh_04_7 p (by omega) (by omega)
                else
                  if hs8 : p < 215 then
                    exact certQ512.checkPRange_sound 4 211 sh_04_8 p (by omega) (by omega)
                  else
                    if hs9 : p < 219 then
                      exact certQ512.checkPRange_sound 4 215 sh_04_9 p (by omega) (by omega)
                    else
                      if hs10 : p < 223 then
                        exact certQ512.checkPRange_sound 4 219 sh_04_10 p (by omega) (by omega)
                      else
                        if hs11 : p < 227 then
                          exact certQ512.checkPRange_sound 4 223 sh_04_11 p (by omega) (by omega)
                        else
                          if hs12 : p < 231 then
                            exact certQ512.checkPRange_sound 4 227 sh_04_12 p (by omega) (by omega)
                          else
                            if hs13 : p < 235 then
                              exact certQ512.checkPRange_sound 4 231 sh_04_13 p (by omega) (by omega)
                            else
                              exact certQ512.checkPRange_sound 1 235 sh_04_14 p (by omega) (by omega)

end Av1324C30aUB
