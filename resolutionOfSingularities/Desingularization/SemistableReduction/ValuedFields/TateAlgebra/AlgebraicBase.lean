import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ExponentQuotient
open MvPowerSeries
open scoped Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : LiftedReductionData p η n n' j m} {E : FieldExtensionData k P}
  {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)

theorem isAlgebraic_base (hR : residueFieldOf T) (hWeightFrame : IsWeightFrame T.toReductionSetting h A) (hL : T.large h) :
    ∀ x : ambientRing m E.Q, IsAlgebraic (baseAlgebra (ex := exponentQuotient T E)
      (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K))) (A.map E.i)) x := by
  classical
  set A0' := baseAlgebra (ex := exponentQuotient T E) (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K))) (A.map E.i)
  obtain ⟨-, y, hy, hG⟩ := hL
  have hfr : ∀ l, ∃ e : Fin M → P, (∀ b, e b ∈ T.K' ∧ ‖e b‖ ≤ 1) ∧ y l = ∑ b, e b • T.coordinate h A b :=
    fun l => exists_frame h A hR hWeightFrame (hy l).1 (hy l).2
  choose e he hye using hfr
  have hyI : ∀ l, y l ∈ integerRing (Fin m) P := by
    intro l
    refine mem_integralSubring.2 ⟨(hy l).2, ?_⟩
    rw [hye l]; exact isRestricted_sum _ _ fun b _ => isRestricted_smul _ (generator_isRestricted h A b)
  set yb : Fin m → MvPolynomial (Fin m) (residue P) := fun l => reduction (y l)
  have hind : AlgebraicIndependent (residue P) yb := by
    rw [algebraicIndependent_iff]
    intro q hq
    by_contra hq0
    obtain ⟨q'', rfl⟩ := exists_lift q
    obtain ⟨hI, hrd⟩ := reduction_aeval y hyI q''
    rw [hq] at hrd
    have hlt := (reduction_eq_zero_iff hI).1 hrd
    obtain ⟨I, hI0⟩ := MvPolynomial.ne_zero_iff.1 hq0
    rw [MvPolynomial.coeff_map] at hI0
    have h1 : ‖(MvPolynomial.map (stalk P).subtype q'').coeff I‖ = 1 := by
      rw [MvPolynomial.coeff_map]; exact (residue_ne_zero_iff _).1 hI0
    have := hG (MvPolynomial.map (stalk P).subtype q'') I
    rw [h1] at this
    exact absurd (this.trans_lt hlt) (lt_irrefl 1)
  have hbasis : IsTranscendenceBasis (residue P) yb := by
    refine hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    rw [MvPolynomial.trdeg_of_isDomain]; simp
  haveI halgP := hbasis.isAlgebraic
  set ι := residueMap (E.i : P →+* E.Q) E.iso
  set Mp : MvPolynomial (Fin m) (residue P) →+* MvPolynomial (Fin m) (residue E.Q) := MvPolynomial.map ι
  have hMp : Function.Injective Mp := MvPolynomial.map_injective _ ι.injective
  have hmemy : ∀ l, Mp (yb l) ∈ A0' := by
    intro l
    rw [show Mp (yb l) = reduction (map (E.i : P →+* E.Q) (y l)) from (reduction_map _ E.iso (hyI l).2).symm,
      hye l, _root_.map_sum]
    have hterm : ∀ b, map (E.i : P →+* E.Q) (e l b • T.coordinate h A b) =
        E.i (e l b) • basisElement (ex := exponentQuotient T E) (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K)))
          (A.map E.i) b := by
      intro b; rw [generator_eq, smul_eq_C_mul, smul_eq_C_mul, _root_.map_mul, MvPowerSeries.map_C]; rfl
    simp only [hterm]
    have hxI : ∀ b, basisElement (ex := exponentQuotient T E) (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K)))
        (A.map E.i) b ∈ integerRing (Fin m) E.Q := fun b => by
      rw [generator_eq]; exact map_mem_integralSubring _ E.iso (generator_mem_ideal h A hR hWeightFrame b)
    have hn : ∀ b, ‖E.i (e l b)‖ ≤ 1 := fun b => by rw [E.iso]; exact (he l b).2
    rw [reduction_sum _ _ fun b _ => smul_mem_integralSubring (hn b) (hxI b)]
    refine Subalgebra.sum_mem _ fun b _ => ?_
    rw [reduction_smul (hn b) (hxI b)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨b, rfl⟩)
  have hmem : ∀ q ∈ Algebra.adjoin (residue P) (Set.range yb), Mp q ∈ A0' := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hmemy l
    | algebraMap c =>
      rw [MvPolynomial.algebraMap_eq]
      show MvPolynomial.map ι (MvPolynomial.C c) ∈ A0'
      rw [MvPolynomial.map_C]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [_root_.map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [_root_.map_mul]; exact Subalgebra.mul_mem _ hx hy
  let ψ : Algebra.adjoin (residue P) (Set.range yb) →+* A0' :=
    (Mp.comp (Algebra.adjoin (residue P) (Set.range yb)).val.toRingHom).codRestrict A0'
      fun q => hmem q q.2
  have hψ : Function.Injective ψ := by
    intro a b hab
    have : Mp a = Mp b := congrArg Subtype.val hab
    exact Subtype.ext (hMp this)
  have hX : ∀ l, IsAlgebraic A0' (MvPolynomial.X l : ambientRing m E.Q) := by
    intro l
    obtain ⟨q, hq0, hq⟩ := halgP.isAlgebraic (MvPolynomial.X l : MvPolynomial (Fin m) (residue P))
    refine ⟨q.map ψ, fun h0 => hq0 ?_, ?_⟩
    · exact Polynomial.map_injective ψ hψ (by rw [h0, Polynomial.map_zero])
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hc : (algebraMap A0' (ambientRing m E.Q)).comp ψ =
          Mp.comp (algebraMap (Algebra.adjoin (residue P) (Set.range yb)) (MvPolynomial (Fin m) (residue P))) :=
        RingHom.ext fun q' => rfl
      rw [hc]
      have : (MvPolynomial.X l : ambientRing m E.Q) = Mp (MvPolynomial.X l) := (MvPolynomial.map_X ι l).symm
      rw [this, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hq, _root_.map_zero]
  intro x
  rw [← Subalgebra.mem_algebraicClosure A0' (ambientRing m E.Q)]
  induction x using MvPolynomial.induction_on with
  | C a => exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a, A0'.algebraMap_mem a⟩ : A0')
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p l hp =>
    exact Subalgebra.mul_mem _ hp ((Subalgebra.mem_algebraicClosure A0' (ambientRing m E.Q)).2 (hX l))

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
