module

public import C30aV2.CertQ512Cfg

@[expose] public section

namespace Av1324C30aUB

private theorem sh_03_0 : certQ512.checkPRange 3 129 = true := by
  decide +kernel
private theorem sh_03_1 : certQ512.checkPRange 3 132 = true := by
  decide +kernel
private theorem sh_03_2 : certQ512.checkPRange 3 135 = true := by
  decide +kernel
private theorem sh_03_3 : certQ512.checkPRange 3 138 = true := by
  decide +kernel
private theorem sh_03_4 : certQ512.checkPRange 3 141 = true := by
  decide +kernel
private theorem sh_03_5 : certQ512.checkPRange 3 144 = true := by
  decide +kernel
private theorem sh_03_6 : certQ512.checkPRange 3 147 = true := by
  decide +kernel
private theorem sh_03_7 : certQ512.checkPRange 3 150 = true := by
  decide +kernel
private theorem sh_03_8 : certQ512.checkPRange 3 153 = true := by
  decide +kernel
private theorem sh_03_9 : certQ512.checkPRange 3 156 = true := by
  decide +kernel
private theorem sh_03_10 : certQ512.checkPRange 3 159 = true := by
  decide +kernel
private theorem sh_03_11 : certQ512.checkPRange 3 162 = true := by
  decide +kernel
private theorem sh_03_12 : certQ512.checkPRange 4 165 = true := by
  decide +kernel
private theorem sh_03_13 : certQ512.checkPRange 4 169 = true := by
  decide +kernel
private theorem sh_03_14 : certQ512.checkPRange 4 173 = true := by
  decide +kernel
private theorem sh_03_15 : certQ512.checkPRange 2 177 = true := by
  decide +kernel

theorem certQ512_shard_03 (p : Nat) (hp0 : 129 ≤ p) (hp1 : p < 179) :
    (∀ q, p ≤ q → q < certQ512.Q → certQ512.checkStateFalse p q = true) ∧
    (∀ q, q < certQ512.Q → certQ512.headBit q = true → certQ512.checkStateTrue p q = true) := by
  have _ := hp0
  have _ := hp1
  if hs0 : p < 132 then
    exact certQ512.checkPRange_sound 3 129 sh_03_0 p hp0 (by omega)
  else
    if hs1 : p < 135 then
      exact certQ512.checkPRange_sound 3 132 sh_03_1 p (by omega) (by omega)
    else
      if hs2 : p < 138 then
        exact certQ512.checkPRange_sound 3 135 sh_03_2 p (by omega) (by omega)
      else
        if hs3 : p < 141 then
          exact certQ512.checkPRange_sound 3 138 sh_03_3 p (by omega) (by omega)
        else
          if hs4 : p < 144 then
            exact certQ512.checkPRange_sound 3 141 sh_03_4 p (by omega) (by omega)
          else
            if hs5 : p < 147 then
              exact certQ512.checkPRange_sound 3 144 sh_03_5 p (by omega) (by omega)
            else
              if hs6 : p < 150 then
                exact certQ512.checkPRange_sound 3 147 sh_03_6 p (by omega) (by omega)
              else
                if hs7 : p < 153 then
                  exact certQ512.checkPRange_sound 3 150 sh_03_7 p (by omega) (by omega)
                else
                  if hs8 : p < 156 then
                    exact certQ512.checkPRange_sound 3 153 sh_03_8 p (by omega) (by omega)
                  else
                    if hs9 : p < 159 then
                      exact certQ512.checkPRange_sound 3 156 sh_03_9 p (by omega) (by omega)
                    else
                      if hs10 : p < 162 then
                        exact certQ512.checkPRange_sound 3 159 sh_03_10 p (by omega) (by omega)
                      else
                        if hs11 : p < 165 then
                          exact certQ512.checkPRange_sound 3 162 sh_03_11 p (by omega) (by omega)
                        else
                          if hs12 : p < 169 then
                            exact certQ512.checkPRange_sound 4 165 sh_03_12 p (by omega) (by omega)
                          else
                            if hs13 : p < 173 then
                              exact certQ512.checkPRange_sound 4 169 sh_03_13 p (by omega) (by omega)
                            else
                              if hs14 : p < 177 then
                                exact certQ512.checkPRange_sound 4 173 sh_03_14 p (by omega) (by omega)
                              else
                                exact certQ512.checkPRange_sound 2 177 sh_03_15 p (by omega) (by omega)

end Av1324C30aUB
