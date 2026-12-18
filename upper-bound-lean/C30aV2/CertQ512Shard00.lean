module

public import C30aV2.CertQ512Cfg

@[expose] public section

namespace Av1324C30aUB

private theorem sh_00_0 : certQ512.checkPRange 2 0 = true := by
  decide +kernel
private theorem sh_00_1 : certQ512.checkPRange 2 2 = true := by
  decide +kernel
private theorem sh_00_2 : certQ512.checkPRange 2 4 = true := by
  decide +kernel
private theorem sh_00_3 : certQ512.checkPRange 3 6 = true := by
  decide +kernel
private theorem sh_00_4 : certQ512.checkPRange 3 9 = true := by
  decide +kernel
private theorem sh_00_5 : certQ512.checkPRange 3 12 = true := by
  decide +kernel
private theorem sh_00_6 : certQ512.checkPRange 3 15 = true := by
  decide +kernel
private theorem sh_00_7 : certQ512.checkPRange 3 18 = true := by
  decide +kernel
private theorem sh_00_8 : certQ512.checkPRange 3 21 = true := by
  decide +kernel
private theorem sh_00_9 : certQ512.checkPRange 3 24 = true := by
  decide +kernel
private theorem sh_00_10 : certQ512.checkPRange 3 27 = true := by
  decide +kernel
private theorem sh_00_11 : certQ512.checkPRange 3 30 = true := by
  decide +kernel
private theorem sh_00_12 : certQ512.checkPRange 3 33 = true := by
  decide +kernel
private theorem sh_00_13 : certQ512.checkPRange 3 36 = true := by
  decide +kernel
private theorem sh_00_14 : certQ512.checkPRange 1 39 = true := by
  decide +kernel

theorem certQ512_shard_00 (p : Nat) (hp0 : 0 ≤ p) (hp1 : p < 40) :
    (∀ q, p ≤ q → q < certQ512.Q → certQ512.checkStateFalse p q = true) ∧
    (∀ q, q < certQ512.Q → certQ512.headBit q = true → certQ512.checkStateTrue p q = true) := by
  have _ := hp0
  have _ := hp1
  if hs0 : p < 2 then
    exact certQ512.checkPRange_sound 2 0 sh_00_0 p hp0 (by omega)
  else
    if hs1 : p < 4 then
      exact certQ512.checkPRange_sound 2 2 sh_00_1 p (by omega) (by omega)
    else
      if hs2 : p < 6 then
        exact certQ512.checkPRange_sound 2 4 sh_00_2 p (by omega) (by omega)
      else
        if hs3 : p < 9 then
          exact certQ512.checkPRange_sound 3 6 sh_00_3 p (by omega) (by omega)
        else
          if hs4 : p < 12 then
            exact certQ512.checkPRange_sound 3 9 sh_00_4 p (by omega) (by omega)
          else
            if hs5 : p < 15 then
              exact certQ512.checkPRange_sound 3 12 sh_00_5 p (by omega) (by omega)
            else
              if hs6 : p < 18 then
                exact certQ512.checkPRange_sound 3 15 sh_00_6 p (by omega) (by omega)
              else
                if hs7 : p < 21 then
                  exact certQ512.checkPRange_sound 3 18 sh_00_7 p (by omega) (by omega)
                else
                  if hs8 : p < 24 then
                    exact certQ512.checkPRange_sound 3 21 sh_00_8 p (by omega) (by omega)
                  else
                    if hs9 : p < 27 then
                      exact certQ512.checkPRange_sound 3 24 sh_00_9 p (by omega) (by omega)
                    else
                      if hs10 : p < 30 then
                        exact certQ512.checkPRange_sound 3 27 sh_00_10 p (by omega) (by omega)
                      else
                        if hs11 : p < 33 then
                          exact certQ512.checkPRange_sound 3 30 sh_00_11 p (by omega) (by omega)
                        else
                          if hs12 : p < 36 then
                            exact certQ512.checkPRange_sound 3 33 sh_00_12 p (by omega) (by omega)
                          else
                            if hs13 : p < 39 then
                              exact certQ512.checkPRange_sound 3 36 sh_00_13 p (by omega) (by omega)
                            else
                              exact certQ512.checkPRange_sound 1 39 sh_00_14 p (by omega) (by omega)

end Av1324C30aUB
