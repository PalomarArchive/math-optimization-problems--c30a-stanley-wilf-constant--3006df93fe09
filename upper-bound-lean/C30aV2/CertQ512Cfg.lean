module

public import C30aV2.ReverseDfaCore
public import C30aV2.CertQ512Dfa
public import C30aV2.CertQ512Z0A
public import C30aV2.CertQ512Z0B
public import C30aV2.CertQ512Z1A
public import C30aV2.CertQ512Z1B
public import C30aV2.CertQ512WitA
public import C30aV2.CertQ512WitB

@[expose] public section

namespace Av1324C30aUB

def certQ512Rfalse (p q : Nat) : Nat :=
  let row := match Nat.blt p 128 with | true => certQ512Z0RowA p | false => certQ512Z0RowB p
  (row >>> (32 * (q - p))) % 4294967296

def certQ512Rtrue (p q : Nat) : Nat :=
  let row := match Nat.blt p 256 with | true => certQ512Z1RowA p | false => certQ512Z1RowB p
  (row >>> (32 * (q - 256))) % 4294967296

def certQ512UWit (p q : Nat) : Nat :=
  let row := match Nat.blt p 128 with | true => certQ512WitRowA p | false => certQ512WitRowB p
  (row >>> (48 * (q - p) + 1)) % 140737488355328

def certQ512SymFlip (p q : Nat) : Bool :=
  let row := match Nat.blt p 128 with | true => certQ512WitRowA p | false => certQ512WitRowB p
  Nat.beq ((row >>> (48 * (q - p))) % 2) 1

def certQ512 : RevDfaCert where
  Q := 512
  q0 := 0
  headBit := certQ512HeadBit
  delta := certQ512Delta
  preds := certQ512Preds
  Rfalse := certQ512Rfalse
  Rtrue := certQ512Rtrue
  uWit := certQ512UWit
  symFlip := certQ512SymFlip
  wDenBase := 17667
  wDen := 9490792367185677048003354243355041
  wTT := 54030657621040784828655468750000000
  wTF := 107830810546875000000000000000000000
  kNum := 5789433
  kDen := 2500000

theorem certQ512_dfa : certQ512.checkDfaSound = true := by
  decide +kernel

end Av1324C30aUB
