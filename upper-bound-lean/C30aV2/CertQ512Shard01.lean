module

public import C30aV2.CertQ512Cfg

@[expose] public section

namespace Av1324C30aUB

private theorem sh_01_0 : certQ512.checkPRange 3 40 = true := by
  decide +kernel
private theorem sh_01_1 : certQ512.checkPRange 3 43 = true := by
  decide +kernel
private theorem sh_01_2 : certQ512.checkPRange 3 46 = true := by
  decide +kernel
private theorem sh_01_3 : certQ512.checkPRange 3 49 = true := by
  decide +kernel
private theorem sh_01_4 : certQ512.checkPRange 3 52 = true := by
  decide +kernel
private theorem sh_01_5 : certQ512.checkPRange 3 55 = true := by
  decide +kernel
private theorem sh_01_6 : certQ512.checkPRange 3 58 = true := by
  decide +kernel
private theorem sh_01_7 : certQ512.checkPRange 3 61 = true := by
  decide +kernel
private theorem sh_01_8 : certQ512.checkPRange 3 64 = true := by
  decide +kernel
private theorem sh_01_9 : certQ512.checkPRange 3 67 = true := by
  decide +kernel
private theorem sh_01_10 : certQ512.checkPRange 3 70 = true := by
  decide +kernel
private theorem sh_01_11 : certQ512.checkPRange 3 73 = true := by
  decide +kernel
private theorem sh_01_12 : certQ512.checkPRange 3 76 = true := by
  decide +kernel
private theorem sh_01_13 : certQ512.checkPRange 3 79 = true := by
  decide +kernel
private theorem sh_01_14 : certQ512.checkPRange 1 82 = true := by
  decide +kernel

theorem certQ512_shard_01 (p : Nat) (hp0 : 40 ≤ p) (hp1 : p < 83) :
    (∀ q, p ≤ q → q < certQ512.Q → certQ512.checkStateFalse p q = true) ∧
    (∀ q, q < certQ512.Q → certQ512.headBit q = true → certQ512.checkStateTrue p q = true) := by
  have _ := hp0
  have _ := hp1
  if hs0 : p < 43 then
    exact certQ512.checkPRange_sound 3 40 sh_01_0 p hp0 (by omega)
  else
    if hs1 : p < 46 then
      exact certQ512.checkPRange_sound 3 43 sh_01_1 p (by omega) (by omega)
    else
      if hs2 : p < 49 then
        exact certQ512.checkPRange_sound 3 46 sh_01_2 p (by omega) (by omega)
      else
        if hs3 : p < 52 then
          exact certQ512.checkPRange_sound 3 49 sh_01_3 p (by omega) (by omega)
        else
          if hs4 : p < 55 then
            exact certQ512.checkPRange_sound 3 52 sh_01_4 p (by omega) (by omega)
          else
            if hs5 : p < 58 then
              exact certQ512.checkPRange_sound 3 55 sh_01_5 p (by omega) (by omega)
            else
              if hs6 : p < 61 then
                exact certQ512.checkPRange_sound 3 58 sh_01_6 p (by omega) (by omega)
              else
                if hs7 : p < 64 then
                  exact certQ512.checkPRange_sound 3 61 sh_01_7 p (by omega) (by omega)
                else
                  if hs8 : p < 67 then
                    exact certQ512.checkPRange_sound 3 64 sh_01_8 p (by omega) (by omega)
                  else
                    if hs9 : p < 70 then
                      exact certQ512.checkPRange_sound 3 67 sh_01_9 p (by omega) (by omega)
                    else
                      if hs10 : p < 73 then
                        exact certQ512.checkPRange_sound 3 70 sh_01_10 p (by omega) (by omega)
                      else
                        if hs11 : p < 76 then
                          exact certQ512.checkPRange_sound 3 73 sh_01_11 p (by omega) (by omega)
                        else
                          if hs12 : p < 79 then
                            exact certQ512.checkPRange_sound 3 76 sh_01_12 p (by omega) (by omega)
                          else
                            if hs13 : p < 82 then
                              exact certQ512.checkPRange_sound 3 79 sh_01_13 p (by omega) (by omega)
                            else
                              exact certQ512.checkPRange_sound 1 82 sh_01_14 p (by omega) (by omega)

end Av1324C30aUB
