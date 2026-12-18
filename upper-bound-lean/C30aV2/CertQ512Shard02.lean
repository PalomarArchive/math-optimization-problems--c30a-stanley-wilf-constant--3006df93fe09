module

public import C30aV2.CertQ512Cfg

@[expose] public section

namespace Av1324C30aUB

private theorem sh_02_0 : certQ512.checkPRange 3 83 = true := by
  decide +kernel
private theorem sh_02_1 : certQ512.checkPRange 3 86 = true := by
  decide +kernel
private theorem sh_02_2 : certQ512.checkPRange 3 89 = true := by
  decide +kernel
private theorem sh_02_3 : certQ512.checkPRange 3 92 = true := by
  decide +kernel
private theorem sh_02_4 : certQ512.checkPRange 3 95 = true := by
  decide +kernel
private theorem sh_02_5 : certQ512.checkPRange 3 98 = true := by
  decide +kernel
private theorem sh_02_6 : certQ512.checkPRange 3 101 = true := by
  decide +kernel
private theorem sh_02_7 : certQ512.checkPRange 3 104 = true := by
  decide +kernel
private theorem sh_02_8 : certQ512.checkPRange 3 107 = true := by
  decide +kernel
private theorem sh_02_9 : certQ512.checkPRange 3 110 = true := by
  decide +kernel
private theorem sh_02_10 : certQ512.checkPRange 3 113 = true := by
  decide +kernel
private theorem sh_02_11 : certQ512.checkPRange 3 116 = true := by
  decide +kernel
private theorem sh_02_12 : certQ512.checkPRange 3 119 = true := by
  decide +kernel
private theorem sh_02_13 : certQ512.checkPRange 3 122 = true := by
  decide +kernel
private theorem sh_02_14 : certQ512.checkPRange 3 125 = true := by
  decide +kernel
private theorem sh_02_15 : certQ512.checkPRange 1 128 = true := by
  decide +kernel

theorem certQ512_shard_02 (p : Nat) (hp0 : 83 ≤ p) (hp1 : p < 129) :
    (∀ q, p ≤ q → q < certQ512.Q → certQ512.checkStateFalse p q = true) ∧
    (∀ q, q < certQ512.Q → certQ512.headBit q = true → certQ512.checkStateTrue p q = true) := by
  have _ := hp0
  have _ := hp1
  if hs0 : p < 86 then
    exact certQ512.checkPRange_sound 3 83 sh_02_0 p hp0 (by omega)
  else
    if hs1 : p < 89 then
      exact certQ512.checkPRange_sound 3 86 sh_02_1 p (by omega) (by omega)
    else
      if hs2 : p < 92 then
        exact certQ512.checkPRange_sound 3 89 sh_02_2 p (by omega) (by omega)
      else
        if hs3 : p < 95 then
          exact certQ512.checkPRange_sound 3 92 sh_02_3 p (by omega) (by omega)
        else
          if hs4 : p < 98 then
            exact certQ512.checkPRange_sound 3 95 sh_02_4 p (by omega) (by omega)
          else
            if hs5 : p < 101 then
              exact certQ512.checkPRange_sound 3 98 sh_02_5 p (by omega) (by omega)
            else
              if hs6 : p < 104 then
                exact certQ512.checkPRange_sound 3 101 sh_02_6 p (by omega) (by omega)
              else
                if hs7 : p < 107 then
                  exact certQ512.checkPRange_sound 3 104 sh_02_7 p (by omega) (by omega)
                else
                  if hs8 : p < 110 then
                    exact certQ512.checkPRange_sound 3 107 sh_02_8 p (by omega) (by omega)
                  else
                    if hs9 : p < 113 then
                      exact certQ512.checkPRange_sound 3 110 sh_02_9 p (by omega) (by omega)
                    else
                      if hs10 : p < 116 then
                        exact certQ512.checkPRange_sound 3 113 sh_02_10 p (by omega) (by omega)
                      else
                        if hs11 : p < 119 then
                          exact certQ512.checkPRange_sound 3 116 sh_02_11 p (by omega) (by omega)
                        else
                          if hs12 : p < 122 then
                            exact certQ512.checkPRange_sound 3 119 sh_02_12 p (by omega) (by omega)
                          else
                            if hs13 : p < 125 then
                              exact certQ512.checkPRange_sound 3 122 sh_02_13 p (by omega) (by omega)
                            else
                              if hs14 : p < 128 then
                                exact certQ512.checkPRange_sound 3 125 sh_02_14 p (by omega) (by omega)
                              else
                                exact certQ512.checkPRange_sound 1 128 sh_02_15 p (by omega) (by omega)

end Av1324C30aUB
