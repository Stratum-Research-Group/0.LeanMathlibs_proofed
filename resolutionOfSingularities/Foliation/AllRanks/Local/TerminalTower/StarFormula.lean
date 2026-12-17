import Foliation.Curves.Local.ThickTowers.RescaledDerivative

namespace Foliation.AllRanks.Local.TerminalTower

open Finset Curves.Local.ThickTowers

variable {k Ω ι : Type*} [Field k] [Field Ω] [Algebra k Ω]

def blockComb {q : ℕ} (c : Fin q → Fin q → Ω) (z : Fin q → Ω) (t : Fin q) : Ω := ∑ s : Fin q, c t s * z s

def blockCoupling (xp : ℝ → Ω) {q : ℕ} (c : Fin q → Fin q → Ω) (ρ : Fin q → ℝ) (u : Fin q → Ω) (t : Fin q) : Ω :=
  ∑ s : Fin q, c t s * xp (ρ s - ρ t) * u s

structure RescaledBlockData (k Ω ι : Type*) [Field k] [Field Ω] [Algebra k Ω] where
  size : ℕ
  coeff : Fin size → Fin size → Ω
  elem : Fin size → Ω
  center : Fin size → Ω
  ρ : Fin size → ℝ
  κ : Fin size → Ω
  evalResidual : Fin size → Ω
  lowerIndices : Finset ι
  lowerElem : ι → Ω
  lowerComb : ι → Ω
  lowerEvalResidual : ι → Ω
  baseDerivation : Derivation k Ω Ω
  partialDeriv : ι → Derivation k Ω Ω
  levelField : IntermediateField k Ω

namespace RescaledBlockData
variable (B : RescaledBlockData k Ω ι) (xp : ℝ → Ω) (D : Derivation k Ω Ω)

def rescaledCoord (t : Fin B.size) : Ω := xp (-B.ρ t) * (B.elem t - B.center t)
def combElem (t : Fin B.size) : Ω := blockComb B.coeff B.elem t
def combCenter (t : Fin B.size) : Ω := blockComb B.coeff B.center t
def residual (t : Fin B.size) : Ω := D (B.elem t) - B.combElem t
def lowerResidual (s : ι) : Ω := D (B.lowerElem s) - B.lowerComb s
def partialCenter (t : Fin B.size) (s : ι) : Ω := B.partialDeriv s (B.center t)
def leadingTerm (t : Fin B.size) : Ω :=
  xp (-B.ρ t) * (B.combCenter t + B.evalResidual t - ∑ s ∈ B.lowerIndices, B.partialCenter t s * B.lowerEvalResidual s - B.baseDerivation (B.center t)
    - ∑ s ∈ B.lowerIndices, B.partialCenter t s * B.lowerComb s)
def coupling (t : Fin B.size) : Ω := blockCoupling xp B.coeff B.ρ (B.rescaledCoord xp) t
def errorTerm (t : Fin B.size) : Ω :=
  xp (-B.ρ t) * (B.residual D t - B.evalResidual t) - ∑ s ∈ B.lowerIndices, B.partialCenter t s * (xp (-B.ρ t) * (B.lowerResidual D s - B.lowerEvalResidual s))

end RescaledBlockData

structure RescaledDerivHyp (B : RescaledBlockData k Ω ι) (Λ : AddSubgroup ℝ) (xp : ℝ → Ω) (D : Derivation k Ω Ω) : Prop where
  xpow_zero : xp 0 = 1
  xpow_add : ∀ a ∈ Λ, ∀ b ∈ Λ, xp (a + b) = xp a * xp b
  ρ_mem : ∀ t, B.ρ t ∈ Λ
  κ_eq : ∀ t, D (xp (B.ρ t)) = B.κ t * xp (B.ρ t)
  center_mem : ∀ t, B.center t ∈ B.levelField
  apply_eq_on_levelField : ∀ a ∈ B.levelField, D a = B.baseDerivation a + ∑ s ∈ B.lowerIndices, B.partialDeriv s a * D (B.lowerElem s)

namespace RescaledBlockData
variable {B : RescaledBlockData k Ω ι} {Λ : AddSubgroup ℝ} {xp : ℝ → Ω} {D : Derivation k Ω Ω}

theorem elem_eq_center_add (H : RescaledDerivHyp B Λ xp D) (t : Fin B.size) : B.elem t = B.center t + xp (B.ρ t) * B.rescaledCoord xp t := by
  have h := monomial_neg_mul_self Λ xp H.xpow_zero H.xpow_add (H.ρ_mem t)
  simp only [rescaledCoord]
  linear_combination (-(B.elem t - B.center t)) * h

theorem combElem_split (H : RescaledDerivHyp B Λ xp D) (t : Fin B.size) :
    xp (-B.ρ t) * B.combElem t = xp (-B.ρ t) * B.combCenter t + B.coupling xp t := by
  simp only [combElem, combCenter, coupling, blockComb, blockCoupling]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have e : xp (B.ρ s - B.ρ t) = xp (-B.ρ t) * xp (B.ρ s) := by
    rw [sub_eq_add_neg, add_comm, H.xpow_add _ (neg_mem (H.ρ_mem t)) _ (H.ρ_mem s)]
  rw [e, elem_eq_center_add H s]; ring

theorem derivation_coord_eq (H : RescaledDerivHyp B Λ xp D) (t : Fin B.size) :
    D (B.rescaledCoord xp t) = xp (-B.ρ t) * B.combElem t
      + xp (-B.ρ t) * (B.residual D t - ∑ s ∈ B.lowerIndices, B.partialCenter t s * B.lowerResidual D s) - B.κ t * B.rescaledCoord xp t
      - xp (-B.ρ t) * (B.baseDerivation (B.center t) + ∑ s ∈ B.lowerIndices, B.partialCenter t s * B.lowerComb s) :=
  derivation_rescaledCoord_eq Λ xp H.xpow_zero H.xpow_add D B.lowerIndices (B.elem t) (B.center t) (B.combElem t) (B.residual D t) (B.baseDerivation (B.center t))
    (B.κ t) (B.rescaledCoord xp t) (B.ρ t) B.lowerElem B.lowerComb (B.lowerResidual D) (B.partialCenter t) (H.ρ_mem t) rfl (H.κ_eq t) rfl
    (fun _ _ => rfl) (H.apply_eq_on_levelField _ (H.center_mem t))

theorem starFormula (H : RescaledDerivHyp B Λ xp D) (t : Fin B.size) :
    D (B.rescaledCoord xp t) = B.leadingTerm xp t + B.coupling xp t - B.κ t * B.rescaledCoord xp t + B.errorTerm xp D t := by
  rw [derivation_coord_eq H t, combElem_split H t]
  have hs : ∑ s ∈ B.lowerIndices, B.partialCenter t s * (xp (-B.ρ t) * (B.lowerResidual D s - B.lowerEvalResidual s))
      = xp (-B.ρ t) * ∑ s ∈ B.lowerIndices, B.partialCenter t s * B.lowerResidual D s - xp (-B.ρ t) * ∑ s ∈ B.lowerIndices, B.partialCenter t s * B.lowerEvalResidual s := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    ring
  simp only [leadingTerm, errorTerm]
  rw [hs]; ring

theorem errorTerm_decomp (H : RescaledDerivHyp B Λ xp D) (R Rj1 : Subring Ω) (hR : Rj1 ≤ R)
    (Np N'p : Fin B.size → ℝ) (Ns ρ0s : ι → ℝ) (σ : ℝ)
    (hNp : ∀ t, Np t ∈ Λ) (hN'p : ∀ t, N'p t ∈ Λ) (hNs : ∀ s ∈ B.lowerIndices, Ns s ∈ Λ)
    (hρ0 : ∀ s ∈ B.lowerIndices, ρ0s s ∈ Λ) (hσ : σ ∈ Λ)
    (htay_p : ∀ t, B.residual D t - B.evalResidual t ∈ monomialMulSet xp R (Np t))
    (htay_s : ∀ s ∈ B.lowerIndices, B.lowerResidual D s - B.lowerEvalResidual s ∈ monomialMulSet xp R (Ns s))
    (hlam : ∀ t, ∀ s ∈ B.lowerIndices, B.partialCenter t s ∈ monomialMulSet xp Rj1 (N'p t - ρ0s s - σ)) (t : Fin B.size) :
    ∃ (e0 : Ω) (es : ι → Ω), B.errorTerm xp D t = e0 + ∑ s ∈ B.lowerIndices, es s ∧ e0 ∈ monomialMulSet xp R (Np t - B.ρ t) ∧
      ∀ s ∈ B.lowerIndices, es s ∈ monomialMulSet xp R (-B.ρ t + (N'p t - ρ0s s - σ) + Ns s) := by
  refine ⟨xp (-B.ρ t) * (B.residual D t - B.evalResidual t),
    fun s => -(B.partialCenter t s * (xp (-B.ρ t) * (B.lowerResidual D s - B.lowerEvalResidual s))), ?_, ?_, ?_⟩
  · simp only [errorTerm, sum_neg_distrib]; ring
  · have := monomial_mul_mem_monomialMulSet Λ xp H.xpow_add (neg_mem (H.ρ_mem t)) (hNp t) (htay_p t)
    rw [show Np t - B.ρ t = -B.ρ t + Np t by ring]; exact this
  · intro s hs
    apply neg_mem_monomialMulSet
    have hl := monomialMulSet_mono xp hR (hlam t s hs)
    have hm := monomial_mul_mem_monomialMulSet Λ xp H.xpow_add (neg_mem (H.ρ_mem t)) (hNs s hs) (htay_s s hs)
    have hlm : N'p t - ρ0s s - σ ∈ Λ := sub_mem (sub_mem (hN'p t) (hρ0 s hs)) hσ
    have := mul_mem_monomialMulSet Λ xp H.xpow_add hlm (add_mem (neg_mem (H.ρ_mem t)) (hNs s hs)) hl hm
    rw [show -B.ρ t + (N'p t - ρ0s s - σ) + Ns s = (N'p t - ρ0s s - σ) + (-B.ρ t + Ns s) by ring]
    exact this

theorem leadingTerm_mem (H : RescaledDerivHyp B Λ xp D)
    (hxp : ∀ t, xp (-B.ρ t) ∈ B.levelField)
    (hc : ∀ t s : Fin B.size, B.coeff t s ∈ B.levelField)
    (hevr : ∀ t, B.evalResidual t ∈ B.levelField) (hevrs : ∀ s ∈ B.lowerIndices, B.lowerEvalResidual s ∈ B.levelField)
    (hpar : ∀ t, B.baseDerivation (B.center t) ∈ B.levelField) (hlam : ∀ t, ∀ s ∈ B.lowerIndices, B.partialCenter t s ∈ B.levelField)
    (hnxt : ∀ s ∈ B.lowerIndices, B.lowerComb s ∈ B.levelField) (t : Fin B.size) : B.leadingTerm xp t ∈ B.levelField := by
  have hA : B.combCenter t ∈ B.levelField := by
    simp only [combCenter, blockComb]
    exact sum_mem fun s _ => mul_mem (hc t s) (H.center_mem s)
  simp only [leadingTerm]
  refine mul_mem (hxp t) (sub_mem (sub_mem (sub_mem (add_mem hA (hevr t)) ?_) (hpar t)) ?_)
  · exact sum_mem fun s hs => mul_mem (hlam t s hs) (hevrs s hs)
  · exact sum_mem fun s hs => mul_mem (hlam t s hs) (hnxt s hs)

end RescaledBlockData

theorem blockCoupling_of_equal_exponents (xp : ℝ → Ω) (hx0 : xp 0 = 1) {q : ℕ} (c : Fin q → Fin q → Ω) (ρ : Fin q → ℝ)
    (u : Fin q → Ω) (hpat : ∀ t t' : Fin q, ρ t' = ρ t) (t : Fin q) :
    blockCoupling xp c ρ u t = ∑ s : Fin q, c t s * u s := by
  simp only [blockCoupling]
  refine sum_congr rfl fun s _ => ?_
  rw [hpat t s, sub_self, hx0, mul_one]

end Foliation.AllRanks.Local.TerminalTower
