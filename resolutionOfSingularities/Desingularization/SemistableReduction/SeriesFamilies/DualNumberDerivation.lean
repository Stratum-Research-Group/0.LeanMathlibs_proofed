import Desingularization.SemistableReduction.SeriesFamilies.DerivationAlong
open MvPolynomial
namespace Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
universe u

def DualNumbers (κ : Type u) [Field κ] : Type u := TrivSqZeroExt κ κ

namespace DualNumbers
variable {κ : Type u} [Field κ]
noncomputable instance instCommRing : CommRing (DualNumbers κ) := inferInstanceAs (CommRing (TrivSqZeroExt κ κ))
def fst (x : DualNumbers κ) : κ := TrivSqZeroExt.fst (x : TrivSqZeroExt κ κ)
def snd (x : DualNumbers κ) : κ := TrivSqZeroExt.snd (x : TrivSqZeroExt κ κ)
def mk (a b : κ) : DualNumbers κ := (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : TrivSqZeroExt κ κ)
@[simp] theorem fst_mk (a b : κ) : fst (mk a b) = a := by simp [fst, mk]
@[simp] theorem snd_mk (a b : κ) : snd (mk a b) = b := by simp [snd, mk]
@[simp] theorem fst_add (x y : DualNumbers κ) : fst (x + y) = fst x + fst y := TrivSqZeroExt.fst_add x y
@[simp] theorem snd_add (x y : DualNumbers κ) : snd (x + y) = snd x + snd y := TrivSqZeroExt.snd_add x y
@[simp] theorem fst_sub (x y : DualNumbers κ) : fst (x - y) = fst x - fst y := TrivSqZeroExt.fst_sub x y
@[simp] theorem fst_mul (x y : DualNumbers κ) : fst (x * y) = fst x * fst y := TrivSqZeroExt.fst_mul x y
@[simp] theorem snd_mul (x y : DualNumbers κ) : snd (x * y) = fst x * snd y + fst y * snd x := by
  have h := TrivSqZeroExt.snd_mul (x : TrivSqZeroExt κ κ) (y : TrivSqZeroExt κ κ)
  rw [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h
  unfold snd fst
  exact h.trans (by ring)
theorem ext_fst_snd {x y : DualNumbers κ} (h1 : fst x = fst y) (h2 : snd x = snd y) : x = y := TrivSqZeroExt.ext h1 h2
end DualNumbers

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_derivation_dual_of_algebraicIndependent {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {d : ℕ} (w : Fin d → κ)
    (hw : AlgebraicIndependent k w) [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range w)) κ]
    (i : Fin d) : ∃ D : κ → κ, IsDerivationAlong (AlgHom.id k κ) D ∧ ∀ l, D (w l) = if l = i then 1 else 0 := by
  classical
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range w)) (IntermediateField.adjoin k (Set.range w)) :=
    .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range w)) κ :=
    Algebra.FormallyEtale.of_isSeparable _ κ
  have hE : Algebra.FormallyEtale (Algebra.adjoin k (Set.range w)) κ :=
    .comp _ (IntermediateField.adjoin k (Set.range w)) _
  set R0 := Algebra.adjoin k (Set.range w)
  let iA : Algebra k (DualNumbers κ) := inferInstanceAs (Algebra k (TrivSqZeroExt κ κ))
  let F : DualNumbers κ →ₐ[k] κ := TrivSqZeroExt.fstHom k κ κ
  have hF : ∀ x, F x = DualNumbers.fst x := fun x => rfl
  have hFa : ∀ c : k, DualNumbers.fst (algebraMap k (DualNumbers κ) c) = algebraMap k κ c := fun c => by
    rw [← hF]; exact F.commutes c
  have hSa : ∀ c : k, DualNumbers.snd (algebraMap k (DualNumbers κ) c) = 0 := fun c => by
    show TrivSqZeroExt.snd (algebraMap k (TrivSqZeroExt κ κ) c) = 0
    rfl
  let φ : MvPolynomial (Fin d) k →ₐ[k] DualNumbers κ :=
    aeval fun l => DualNumbers.mk (w l) (if l = i then 1 else 0)
  let ψ0 : R0 →ₐ[k] DualNumbers κ := φ.comp hw.aevalEquiv.symm.toAlgHom
  let _ : Algebra R0 (DualNumbers κ) := ψ0.toRingHom.toAlgebra
  have hcomp : F.comp φ = aeval w := by
    apply MvPolynomial.algHom_ext; intro l; simp [φ, hF]
  have hfst : ∀ r : R0, DualNumbers.fst (ψ0 r) = (r : κ) := by
    intro r
    obtain ⟨p, rfl⟩ := hw.aevalEquiv.surjective r
    have h1 : ψ0 (hw.aevalEquiv p) = φ p := by simp [ψ0]
    rw [h1, show ((hw.aevalEquiv p : R0) : κ) = aeval w p from hw.algebraMap_aevalEquiv p, ← hF]
    exact congrArg (fun f => f p) hcomp
  let I : Ideal (DualNumbers κ) := RingHom.ker F
  have hI : IsNilpotent I := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff]
    refine Submodule.mul_le.mpr fun x hx y hy => ?_
    have hx' : DualNumbers.fst x = 0 := hx
    have hy' : DualNumbers.fst y = 0 := hy
    rw [Submodule.mem_bot]
    refine DualNumbers.ext_fst_snd ?_ ?_
    · rw [DualNumbers.fst_mul, hx', zero_mul]; rfl
    · rw [DualNumbers.snd_mul, hx', hy', zero_mul, zero_mul, add_zero]; rfl
  have hmkeq : ∀ x y : DualNumbers κ, Ideal.Quotient.mk I x = Ideal.Quotient.mk I y ↔ DualNumbers.fst x = DualNumbers.fst y := by
    intro x y
    rw [Ideal.Quotient.eq]
    change F (x - y) = 0 ↔ _
    rw [map_sub, hF, hF, sub_eq_zero]
  let inlD : κ →+* DualNumbers κ := TrivSqZeroExt.inlHom κ κ
  have hinl : ∀ c, DualNumbers.fst (inlD c) = c := fun c => rfl
  let g0 : κ →+* DualNumbers κ ⧸ I := (Ideal.Quotient.mk I).comp inlD
  have hg0' : ∀ r : R0, g0 (algebraMap R0 κ r) = algebraMap R0 (DualNumbers κ ⧸ I) r := by
    intro r
    change Ideal.Quotient.mk I (inlD _) = Ideal.Quotient.mk I (ψ0 r)
    rw [hmkeq, hinl]
    exact (hfst r).symm
  let g : κ →ₐ[R0] DualNumbers κ ⧸ I := { g0 with commutes' := hg0' }
  let L := Algebra.FormallySmooth.lift I hI g
  have hL : ∀ c, DualNumbers.fst (L c) = c := by
    intro c
    have := Algebra.FormallySmooth.mk_lift I hI g c
    change Ideal.Quotient.mk I (L c) = Ideal.Quotient.mk I (inlD c) at this
    rw [hmkeq, hinl] at this
    exact this
  have hLr : ∀ r : R0, L (r : κ) = ψ0 r := fun r => L.commutes r
  refine ⟨fun c => DualNumbers.snd (L c), ⟨fun a b => by simp [map_add], fun a b => ?_, fun c => ?_⟩, fun l => ?_⟩
  · simp only [map_mul, DualNumbers.snd_mul, hL, AlgHom.id_apply]
  · have : algebraMap k κ c = ((algebraMap k R0 c : R0) : κ) := rfl
    rw [this, hLr, AlgHom.commutes, hSa]
  · have hw' : w l = ((⟨w l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : R0) : κ) := rfl
    have hs : hw.aevalEquiv.symm ⟨w l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ = X l := by
      rw [AlgEquiv.symm_apply_eq]; apply Subtype.ext
      rw [show ((hw.aevalEquiv (X l) : R0) : κ) = aeval w (X l) from hw.algebraMap_aevalEquiv _, aeval_X]
    show DualNumbers.snd (L (w l)) = _
    rw [hw', hLr]
    simp [ψ0, hs, φ]

end Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
