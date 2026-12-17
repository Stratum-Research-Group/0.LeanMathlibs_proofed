import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.FlagBases
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.AffineReductionProperties
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h))
  (hX : ∀ l, IsInvariant ex (X l : MvPowerSeries (Fin m) Q))
  {M : ℕ} {hfam : Fin M → L} (Fb : FlagBasis ex hfam)

include hr in
theorem FlagBasis.residueAction_flag {g : Q ≃+* Q} (hg : grading ex g) (s : Fin M) :
    reducedGroupElement hr hX g (Fb.coeff s) - Fb.coeff s ∈ Submodule.span (residue Q) (Fb.coeff '' {j | j < s}) := by
  by_cases hF : Fb.F s = 0
  · have h0 : Fb.coeff s = 0 := by rw [FlagBasis.coeff, FlagBasis.vector, hF, smul_zero, reduction_zero]
    rw [h0, show reducedGroupElement hr hX g 0 = 0 from (ringHomOfGroup hr hX hg).map_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨huV, huI⟩ := Fb.unit_mem hr s
  have hun := Fb.norm_unit hr hF
  set lam := Fb.lam s
  have hlam : lam ≠ 0 := by
    intro h; have := Fb.lam_norm s; rw [← show lam = Fb.lam s from rfl, h, norm_zero] at this
    exact (inv_pos.2 (supNorm_pos (Fb.bdd s) hF)).ne' this.symm
  set S : Set (Fin M) := {j | j < s}
  set w := Fb.F s - ex (hfam s)
  have hw : w ∈ Submodule.span Q ((fun a => ex (hfam a)) '' S) := Fb.flag s
  have hwspan : w ∈ Submodule.span Q (Set.range fun a => ex (hfam a)) :=
    Submodule.span_mono (Set.image_subset_range _ _) hw
  have hwV := (span_restrict hr hwspan).1
  have hFs : Fb.F s = ex (hfam s) + w := by simp [w]
  have hgw : groupAction ex g w ∈ Submodule.span Q ((fun a => ex (hfam a)) '' S) := by
    obtain ⟨c, hc, hwc⟩ := span_representation _ S hw
    rw [action_eq hr hg hwc]
    exact mem_span_of_representation (fun a => ex (hfam a)) S (fun j => g (c j))
      (fun j hj => by rw [hc j hj, _root_.map_zero])
  have hgu : groupAction ex g (Fb.vector s) = g lam • (ex (hfam s) + groupAction ex g w) := by
    rw [FlagBasis.vector, action_smul hr hg _ (Fb.polynomial_mem hr s).1, hFs, action_add hr hg (exists_mem_integers hr _) hwV, exists_action hr hg]
  set μ := g lam * lam⁻¹
  have hμu : μ • Fb.vector s = g lam • (ex (hfam s) + w) := by
    rw [FlagBasis.vector, smul_smul, mul_assoc, inv_mul_cancel₀ hlam, mul_one, hFs]
  set r := groupAction ex g (Fb.vector s) - μ • Fb.vector s
  have hr_eq : r = g lam • (groupAction ex g w - w) := by
    simp only [r, hgu, hμu, smul_add, smul_sub]; abel
  have hrspan : r ∈ Submodule.span Q (Fb.F '' S) := by
    rw [Fb.fl_eq, hr_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hgw hw)
  have hμn : ‖μ‖ = 1 := by
    rw [norm_mul, norm_inv, norm_map hg, mul_inv_cancel₀ (norm_ne_zero_iff.2 hlam)]
  have hgI := action_mem_ideal hr hg huV huI
  have hμI : μ • Fb.vector s ∈ integerRing (Fin m) Q := smul_mem_integralSubring hμn.le huI
  have hrI : r ∈ integerRing (Fin m) Q := (integerRing _ Q).sub_mem hgI hμI
  have hrd := Fb.reduction_mem hr S hrspan (gaussNorm_le_one_of_mem hrI)
  have hμ1 : residueClass μ = 1 := by
    rw [← residueCoeff_one (E := Q)]
    refine residueCoeff_congr hμn.le (by simp) ?_
    have : μ - 1 = (g lam - lam) * lam⁻¹ := by
      simp only [μ]; field_simp
    rw [this, norm_mul, norm_inv]
    rw [mul_inv_lt_iff₀ (norm_pos_iff.2 hlam), one_mul]
    exact hg.1 lam hlam
  have hsplit : groupAction ex g (Fb.vector s) = μ • Fb.vector s + r := by simp [r]
  rw [FlagBasis.coeff, residueAction_reduction hr hX hg huV huI, hsplit, reduction_add hμI hrI, reduction_smul hμn.le huI, hμ1, map_one,
    one_mul, add_sub_cancel_left]
  exact hrd

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h))
  {M : ℕ} (hfam : Fin M → L) (B : Matrix (Fin M) (Fin M) Q)

noncomputable def baseAlgebra : Subalgebra (residue Q) (ambientRing m Q) :=
  Algebra.adjoin (residue Q) (Set.range fun a => reduction (basisElement (ex := ex) hfam B a))

omit [CompleteSpace Q] in
lemma span_flag {κ : Type u} [Field κ] {N : ℕ} {A : Type u} [CommRing A] [Algebra κ A] (a : Fin N → A)
    (φ : A ≃ₐ[κ] A) (hφ : ∀ s, φ (a s) - a s ∈ Submodule.span κ (a '' {j | j < s})) (s : Fin N)
    (y : A) (hy : y ∈ Submodule.span κ (a '' {j | j < s})) : φ y ∈ Submodule.span κ (a '' {j | j < s}) := by
  have : Submodule.span κ (a '' {j | j < s}) ≤
      (Submodule.span κ (a '' {j | j < s})).comap φ.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    show φ (a j) ∈ Submodule.span κ (a '' {j | j < s})
    have h1 : φ (a j) = (φ (a j) - a j) + a j := by abel
    rw [h1]
    refine Submodule.add_mem _ ?_ (Submodule.subset_span ⟨j, hj, rfl⟩)
    have hlt : {j' : Fin N | j' < j} ⊆ {j' | j' < s} := by
      intro j' hj'
      exact lt_trans (show j' < j from hj') (show j < s from hj)
    exact Submodule.span_mono (Set.image_mono hlt) (hφ j)
  exact this hy

include hr in
theorem finite_of_invariant (hFlatModel : ExistsFlatModel.{u}) {κ₀ : Type u} [Field κ₀] [Infinite κ₀] (ι : κ₀ →+* residue Q)
    (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Q) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x : Q, ‖x‖ = r)
    (hXs : ∀ l, (X l : MvPowerSeries (Fin m) Q) ∈ Submodule.span Q (Set.range fun a => ex (hfam a)))
    (hxr : ∀ a, basisElement (ex := ex) hfam B a ∈ integerRing (Fin m) Q)
    (ht : ∃ t : Fin m → residue Q, ringGenerators ι t)
    (hgen : ∀ w : Fin m → residue Q, ringGenerators ι w → ∃ (g : Q ≃+* Q) (z : Fin m → Q), grading ex g ∧
      (∀ l, ‖z l‖ ≤ 1) ∧ (∀ l, residueClass (z l) = w l) ∧ (∀ h, g (constantCoeff (ex h)) = evalAt z (ex h)) ∧
      (∃ U : Matrix (Fin M) (Fin M) Q, (∀ a b, ‖U a b‖ ≤ 1) ∧ ∀ a l, g (B a l) = ∑ b, U a b * B b l) ∧
      (∃ U : Matrix (Fin M) (Fin M) Q, (∀ a b, ‖U a b‖ ≤ 1) ∧ ∀ a l, g.symm (B a l) = ∑ b, U a b * B b l))
    (halg : ∀ x : ambientRing m Q, IsAlgebraic (baseAlgebra (ex := ex) hfam B) x) :
    Module.Finite (baseAlgebra (ex := ex) hfam B) (ambientRing m Q) := by
  have hX : ∀ l, IsInvariant ex (X l : MvPowerSeries (Fin m) Q) := fun l => (span_restrict hr (hXs l)).1
  obtain ⟨Fb⟩ := exists_adaptedBasis hr hfam hsph honto
  set A₀ := baseAlgebra (ex := ex) hfam B
  let P : (ambientRing m Q ≃ₐ[residue Q] ambientRing m Q) → Prop := fun φ =>
    (∀ s, φ (Fb.coeff s) - Fb.coeff s ∈ Submodule.span (residue Q) (Fb.coeff '' {j | j < s})) ∧ ∀ y ∈ A₀, φ y ∈ A₀
  have Pmul : ∀ φ ψ, P φ → P ψ → P (φ * ψ) := by
    intro φ ψ hφ hψ
    refine ⟨fun s => ?_, fun y hy => hφ.2 _ (hψ.2 y hy)⟩
    rw [AlgEquiv.mul_apply]
    have : φ (ψ (Fb.coeff s)) - Fb.coeff s = φ (ψ (Fb.coeff s) - Fb.coeff s) + (φ (Fb.coeff s) - Fb.coeff s) := by
      rw [_root_.map_sub]; abel
    rw [this]
    exact Submodule.add_mem _ (span_flag Fb.coeff φ hφ.1 s _ (hψ.1 s)) (hφ.1 s)
  have Pone : P 1 := ⟨fun s => by simp, fun y hy => by simpa using hy⟩
  let Γ : Subgroup (ambientRing m Q ≃ₐ[residue Q] ambientRing m Q) :=
    { carrier := {φ | P φ ∧ P φ⁻¹}
      mul_mem' := fun {φ ψ} hφ hψ => ⟨Pmul φ ψ hφ.1 hψ.1, by rw [mul_inv_rev]; exact Pmul _ _ hψ.2 hφ.2⟩
      one_mem' := ⟨Pone, by rw [inv_one]; exact Pone⟩
      inv_mem' := fun {φ} hφ => ⟨hφ.2, by rw [inv_inv]; exact hφ.1⟩ }
  refine hFlatModel (residue Q) (ambientRing m Q) Γ M Fb.coeff A₀ (Fb.adjoin_eq hr hXs) (fun φ hφ s => hφ.1.1 s)
    (fun x hx => ?_) (fun φ hφ => hφ.1.2) halg
  obtain ⟨t, ht⟩ := ht
  have hc := isConstant_of_generator ι ht x (fun w hw => ?_)
  · rw [hc]; exact Subalgebra.algebraMap_mem _ _
  obtain ⟨g, z, hg, hz1, hzw, hgz, ⟨U, hU, hgB⟩, ⟨U', hU', hgB'⟩⟩ := hgen w hw
  have hmem : ringEquivOfGroup hr hX hg ∈ Γ := by
    refine ⟨⟨fun s => Fb.residueAction_flag hr hX hg s, residueAction_adjoin hr hX hfam B hg hxr U hU hgB⟩, ?_⟩
    refine ⟨fun s => ?_, fun y hy => ?_⟩
    · exact Fb.residueAction_flag hr hX hg.symm s
    · exact residueAction_adjoin hr hX hfam B hg.symm hxr U' hU' hgB' y hy
  have hfix : reducedGroupElement hr hX g x = x := hx _ hmem
  have := eval_of_isInvariant hr hX hg x hfix hz1 hgz
  have hzw' : (fun l => residueClass (z l)) = w := funext hzw
  rw [hzw'] at this; exact this

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
