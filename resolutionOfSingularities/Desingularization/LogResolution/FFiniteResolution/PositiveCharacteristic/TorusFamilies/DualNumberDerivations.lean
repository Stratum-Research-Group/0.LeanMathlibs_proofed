import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueBasisDescent
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResiduePBasisLift
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegreeTrdegFormula
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
universe u

def DualNumbers (κ : Type u) [Field κ] : Type u := TrivSqZeroExt κ κ

namespace DualNumbers
variable {κ : Type u} [Field κ]

noncomputable instance instCommRing : CommRing (DualNumbers κ) :=
  inferInstanceAs (CommRing (TrivSqZeroExt κ κ))

def fst (x : DualNumbers κ) : κ := TrivSqZeroExt.fst (x : TrivSqZeroExt κ κ)

def snd (x : DualNumbers κ) : κ := TrivSqZeroExt.snd (x : TrivSqZeroExt κ κ)

def mk (a b : κ) : DualNumbers κ := (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : TrivSqZeroExt κ κ)

@[simp] theorem fst_mk (a b : κ) : fst (mk a b) = a := by simp [fst, mk]

@[simp] theorem snd_mk (a b : κ) : snd (mk a b) = b := by simp [snd, mk]

@[simp] theorem fst_add (x y : DualNumbers κ) : fst (x + y) = fst x + fst y :=
  TrivSqZeroExt.fst_add x y

@[simp] theorem snd_add (x y : DualNumbers κ) : snd (x + y) = snd x + snd y :=
  TrivSqZeroExt.snd_add x y

@[simp] theorem fst_sub (x y : DualNumbers κ) : fst (x - y) = fst x - fst y :=
  TrivSqZeroExt.fst_sub x y

@[simp] theorem fst_mul (x y : DualNumbers κ) : fst (x * y) = fst x * fst y :=
  TrivSqZeroExt.fst_mul x y

@[simp] theorem snd_mul (x y : DualNumbers κ) : snd (x * y) = fst x * snd y + fst y * snd x := by
  have h := TrivSqZeroExt.snd_mul (x : TrivSqZeroExt κ κ) (y : TrivSqZeroExt κ κ)
  rw [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h
  unfold snd fst
  exact h.trans (by ring)

end DualNumbers

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
