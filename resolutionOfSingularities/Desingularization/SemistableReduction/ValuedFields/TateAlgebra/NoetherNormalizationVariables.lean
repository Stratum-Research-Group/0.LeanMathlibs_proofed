import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IntegralTransfer
open Polynomial

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.NoetherNormalization

theorem finite_of_isIntegral {κ P : Type*} [Field κ] [CommRing P] [Algebra κ P] [Algebra.FiniteType κ P]
    {M : ℕ} (x : Fin M → P) (T : Subalgebra κ P) (hx : ∀ a, IsIntegral T (x a))
    (hfin : Module.Finite (Algebra.adjoin κ (Set.range x)) P) : Module.Finite T P := by
  have hle : Algebra.adjoin κ (Set.range x) ≤ (integralClosure T P).restrictScalars κ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact hx a
  have hall : ∀ p : P, IsIntegral T p := by
    intro p
    have h1 : IsIntegral (Algebra.adjoin κ (Set.range x)) p := IsIntegral.of_finite _ p
    exact isIntegral_trans T _ (fun u hu => hle hu) h1
  have : Algebra.IsIntegral T P := ⟨hall⟩
  have : Algebra.FiniteType T P := Algebra.FiniteType.of_restrictScalars_finiteType κ T P
  exact Algebra.IsIntegral.finite

theorem card_noetherNormalization_variables {k₀ κ : Type u} [Field k₀] [Field κ] [Algebra k₀ κ] {m M : ℕ}
    (R : Subalgebra k₀ (MvPolynomial (Fin m) κ)) (x : Fin M → MvPolynomial (Fin m) κ)
    (hxR : ∀ a, x a ∈ R) (hfin : Module.Finite (Algebra.adjoin κ (Set.range x)) (MvPolynomial (Fin m) κ))
    (h2 : ∀ w : Fin (m + 1) → R, ¬ AlgebraicIndependent k₀ w) :
    ∃ w : Fin m → MvPolynomial (Fin m) κ, (∀ i, w i ∈ Algebra.adjoin k₀ (Set.range x)) ∧
      AlgebraicIndependent k₀ w ∧ AlgebraicIndependent κ w ∧
      Module.Finite (Algebra.adjoin κ (Set.range w)) (MvPolynomial (Fin m) κ) ∧
      ∀ a, IsIntegral (Algebra.adjoin k₀ (Set.range w)) (x a) := by
  classical
  let S := Algebra.adjoin k₀ (Set.range x)
  haveI : Algebra.FiniteType k₀ S :=
    (Subalgebra.fg_iff_finiteType S).1 ⟨(Set.finite_range x).toFinset, by simp [S]⟩
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k₀ S
  let w0 : Fin s → MvPolynomial (Fin m) κ := fun i => (g (MvPolynomial.X i) : _)
  have hg : S.val.comp g = MvPolynomial.aeval w0 := MvPolynomial.algHom_ext fun i => by simp [w0]
  have hw0 : AlgebraicIndependent k₀ w0 := by
    rw [algebraicIndependent_iff_injective_aeval, ← hg]
    exact Subtype.val_injective.comp hinj
  have hw0S : ∀ i, w0 i ∈ S := fun i => (g (MvPolynomial.X i)).2
  have hSR : S ≤ R := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨a, rfl⟩; exact hxR a
  have hsm : s ≤ m := by
    by_contra hc
    push Not at hc
    apply h2 (fun i => ⟨w0 (Fin.castLE hc i), hSR (hw0S _)⟩)
    exact AlgebraicIndependent.of_comp R.val (hw0.comp _ (Fin.castLE_injective _))
  let T := Algebra.adjoin k₀ (Set.range w0)
  have hxT : ∀ a, IsIntegral T (x a) := by
    intro a
    letI := g.toRingHom.toAlgebra
    have hi : IsIntegral (MvPolynomial (Fin s) k₀) (⟨x a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : S) :=
      hint _
    let φ : MvPolynomial (Fin s) k₀ →+* T :=
      (MvPolynomial.aeval (fun i => (⟨w0 i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : T))).toRingHom
    have := isIntegral_transfer (B := MvPolynomial (Fin m) κ) φ S.val.toRingHom (fun r => by
      change (T.val.comp (MvPolynomial.aeval _)) r = (S.val.comp g) r
      rw [hg]
      congr 1
      exact MvPolynomial.algHom_ext fun i => by simp) hi
    simpa using this
  let Tκ := Algebra.adjoin κ (Set.range w0)
  have hTT : ∀ t : T, (t : MvPolynomial (Fin m) κ) ∈ Tκ := fun t => by
    have hle : T ≤ Tκ.restrictScalars k₀ := Algebra.adjoin_le (fun y hy => by
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]; exact Algebra.subset_adjoin hy)
    exact hle t.2
  have hxTκ : ∀ a, IsIntegral Tκ (x a) := fun a => by
    let φ : T →+* Tκ :=
      { toFun := fun t => ⟨t, hTT t⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact isIntegral_transfer φ (RingHom.id _) (fun _ => rfl) (hxT a)
  have hfinw : Module.Finite Tκ (MvPolynomial (Fin m) κ) := finite_of_isIntegral x Tκ hxTκ hfin
  have : Algebra.IsIntegral Tκ (MvPolynomial (Fin m) κ) := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsAlgebraic Tκ (MvPolynomial (Fin m) κ) := Algebra.IsIntegral.isAlgebraic
  have hms : m ≤ s := by
    have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk κ (Set.range w0)
    rw [MvPolynomial.trdeg_of_isDomain] at h
    have h3 : (m : Cardinal.{u}) ≤ Cardinal.mk (Set.range w0) := by simpa using h
    have h4 : Cardinal.mk (Set.range w0) ≤ (s : Cardinal.{u}) := by
      have := Cardinal.mk_range_le_lift (f := w0); simpa using this
    exact_mod_cast h3.trans h4
  obtain rfl : s = m := le_antisymm hsm hms
  refine ⟨w0, hw0S, hw0, ?_, hfinw, hxT⟩
  have hb : IsTranscendenceBasis κ w0 :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite κ w0 (by simp)
  exact hb.1

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.NoetherNormalization
