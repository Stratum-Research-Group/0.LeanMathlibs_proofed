import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
import Desingularization.SemistableReduction.PolydiscInvariance.LaurentMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra IsLocalRing MvPolynomial
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem isUnitIn_iff_isUnit (R : Subalgebra k K) (x : R) : Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (b := (⟨_, hi⟩ : R)) (Subtype.ext (by simp [h0]))
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2

theorem isUnitIn_iff_residue_ne_zero (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ residue R x ≠ 0 := by
  rw [isUnitIn_iff_isUnit, Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem mem_nonUnits_iff_mem_maximalIdeal (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    (x : K) ∈ Desingularization.LogRegularModels.nonUnits R ↔ x ∈ maximalIdeal R := by
  simp only [Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq, isUnitIn_iff_isUnit, SetLike.coe_mem, true_and, mem_maximalIdeal,
    mem_nonunits_iff]

theorem mem_nonUnits_iff_residue_eq_zero (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    (x : K) ∈ Desingularization.LogRegularModels.nonUnits R ↔ residue R x = 0 := by
  rw [mem_nonUnits_iff_mem_maximalIdeal, residue_eq_zero_iff]

theorem spanIn_image_eq_image_span (R : Subalgebra k K) (T : Set R) :
    Desingularization.LogRegularModels.spanIn R (((↑) : R → K) '' T) = ((↑) : R → K) '' (Ideal.span T : Set R) := by
  unfold Desingularization.LogRegularModels.spanIn
  have h : (((↑) : R → K)) = (Algebra.linearMap R K : R → K) := rfl
  rw [h, Submodule.span_image, Submodule.map_coe]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) [IsLocalRing R]

noncomputable def residueAlgHom : R →ₐ[k] ResidueField R := IsScalarTower.toAlgHom k R (ResidueField R)

theorem residueAlgHom_apply (x : R) : residueAlgHom R x = residue R x := by
  simp [residueAlgHom, ResidueField.algebraMap_eq]

theorem aeval_coe {σ : Type*} (g : σ → R) (p : MvPolynomial σ k) :
    aeval (fun i => (g i : K)) p = ((aeval g p : R) : K) :=
  (comp_aeval_apply (f := g) R.val p).symm

theorem residue_aeval {σ : Type*} (g : σ → R) (p : MvPolynomial σ k) :
    residue R (aeval g p) = aeval (fun i => residue R (g i)) p := by
  rw [← residueAlgHom_apply, comp_aeval_apply]; simp only [residueAlgHom_apply]

theorem optionElim_coe {d : ℕ} (f : R) (w : Fin d → R) :
    (fun o : Option (Fin d) => Option.elim o (f : K) (fun i => (w i : K))) =
      fun o => ((Option.elim o f w : R) : K) := by
  funext o; cases o <;> rfl

theorem residue_optionElim {d : ℕ} (f : R) (w : Fin d → R) :
    (fun o : Option (Fin d) => residue R (Option.elim o f w)) =
      fun o => Option.elim o (residue R f) (fun i => residue R (w i)) := by
  funext o; cases o <;> rfl

theorem trdeg_residueField_eq {d : ℕ} (W : Fin d → K) (hR : Desingularization.LogRegularModels.IsResidueTranscendenceBasis R W) :
    Algebra.trdeg k (ResidueField R) = d := by
  have hW : ∀ i, W i ∈ R := fun i => by
    have := (hR.1 (X i) (X_ne_zero i)).1
    simpa using this
  set w : Fin d → R := fun i => ⟨W i, hW i⟩
  have hWw : W = fun i => ((w i : R) : K) := rfl
  set Wb : Fin d → ResidueField R := fun i => residue R (w i)
  have hind : AlgebraicIndependent k Wb := by
    rw [algebraicIndependent_iff]
    intro p hp; by_contra hne
    have hu := hR.1 p hne
    rw [hWw, aeval_coe, isUnitIn_iff_residue_ne_zero, residue_aeval] at hu
    exact hu hp
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range Wb)) (ResidueField R) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨g, rfl⟩ := residue_surjective x
    obtain ⟨q, hq0, hq⟩ := hR.2 g g.2
    rw [hWw, optionElim_coe, aeval_coe, mem_nonUnits_iff_residue_eq_zero, residue_aeval, residue_optionElim] at hq
    by_contra ht
    have := (AlgebraicIndependent.option_iff (a := residue R g)).2 ⟨hind, ht⟩
    exact hq0 ((algebraicIndependent_iff.1 this) q hq)
  have hb : IsTranscendenceBasis k Wb := hind.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have := hb.lift_cardinalMk_eq_trdeg
  simpa using this.symm

end

theorem prime_monomialCoord {k : Type u} [Field k] (hB : SubalgebraSpectrumProperties k) (hP : LogCharts.DimensionFormulaAtPoint k) {K : Type u} [Field K] [Algebra k K]
    {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (i : Fin C.r) :
    ∀ f ∈ C.R, ∀ g ∈ C.R, f * g / C.x i ∈ C.R → f / C.x i ∈ C.R ∨ g / C.x i ∈ C.R := by
  obtain ⟨hloc, -, -, hNoeth, -, -, -⟩ := hB.pt C.pt
  have : IsLocalRing C.R := hB.loc_iff.1 hloc
  have : IsNoetherianRing C.R := hNoeth
  have hxR : ∀ i, C.x i ∈ C.R := fun i => (monomialCoord_mem_nonUnits C i).1
  have hyR : ∀ j, C.y j ∈ C.R := fun j =>
    (show C.y j ∈ Desingularization.LogRegularModels.nonUnits C.R by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)).1
  set xR : Fin C.r → C.R := fun i => ⟨C.x i, hxR i⟩
  set yR : Fin C.c → C.R := fun j => ⟨C.y j, hyR j⟩
  set z : Fin (C.r + C.c) → C.R := Fin.append xR yR
  have hzl : ∀ i, z (Fin.castAdd C.c i) = xR i := fun i => Fin.append_left _ _ i
  have hzr : ∀ j, z (Fin.natAdd C.r j) = yR j := fun j => Fin.append_right _ _ j
  have hzm : ∀ j, z j ∈ maximalIdeal C.R := by
    intro j; rw [← mem_nonUnits_iff_mem_maximalIdeal]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) j
    · rw [hzl]; exact monomialCoord_mem_nonUnits C i
    · rw [hzr]; rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have hrange : Set.range C.x ∪ Set.range C.y = ((↑) : C.R → K) '' Set.range z := by
    ext f; constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨z (Fin.castAdd C.c i), ⟨_, rfl⟩, by rw [hzl]⟩
      · exact ⟨z (Fin.natAdd C.r j), ⟨_, rfl⟩, by rw [hzr]⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) j
      · rw [hzl]; exact Or.inl ⟨i, rfl⟩
      · rw [hzr]; exact Or.inr ⟨j, rfl⟩
  have hspan : Ideal.span (Set.range z) = maximalIdeal C.R := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hzm j
    · intro x hx
      have h1 : (x : K) ∈ Desingularization.LogRegularModels.nonUnits C.R := (mem_nonUnits_iff_mem_maximalIdeal C.R x).2 hx
      rw [C.maxl, hrange, spanIn_image_eq_image_span] at h1
      obtain ⟨x', hx', hxx⟩ := h1
      rwa [← Subtype.coe_injective hxx]
  have hres := trdeg_residueField_eq C.R C.W C.res
  obtain ⟨h, d', hdim, hd', hsum⟩ := hP K C.R (C.r + C.c + C.d) C.pt C.dim
  have hdd : d' = C.d := by rw [hres] at hd'; exact_mod_cast hd'.symm
  have hh : h = C.r + C.c := by omega
  subst hh
  have hsf : (maximalIdeal C.R).spanFinrank ≤ C.r + C.c := by
    rw [← hspan]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := C.R) (Set.finite_range z)
    have h2 : (Set.range z).ncard ≤ C.r + C.c := by
      rw [← Set.image_univ]
      calc (z '' Set.univ).ncard ≤ (Set.univ : Set (Fin (C.r + C.c))).ncard :=
            Set.ncard_image_le Set.finite_univ
        _ = C.r + C.c := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact h1.trans h2
  have hreg : IsRegularLocalRing C.R := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hdim]; exact_mod_cast hsf
  have hfr : Module.finrank (ResidueField C.R) (CotangentSpace C.R) = C.r + C.c := by
    rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    have := hreg.spanFinrank_maximalIdeal
    rw [hdim] at this; exact_mod_cast this
  have hli : LinearIndependent (ResidueField C.R)
      (fun j => (maximalIdeal C.R).toCotangent ⟨z j, hzm j⟩) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · rw [top_le_iff]
      have hr : Set.range (fun j => (maximalIdeal C.R).toCotangent ⟨z j, hzm j⟩) =
          (maximalIdeal C.R).toCotangent '' Set.range (fun j => (⟨z j, hzm j⟩ : maximalIdeal C.R)) := by
        rw [← Set.range_comp]; rfl
      rw [hr, IsLocalRing.CotangentSpace.span_image_eq_top_iff]
      apply Submodule.map_injective_of_injective (maximalIdeal C.R).injective_subtype
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
      exact hspan
    · rw [Fintype.card_fin, hfr]
  have hprime := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isPrime_span_singleton z hzm hli (Fin.castAdd C.c i)
  rw [hzl] at hprime
  intro f hf g hg hfg
  have hx0 := C.x_ne i
  have hmem : (⟨f, hf⟩ : C.R) * ⟨g, hg⟩ ∈ Ideal.span {xR i} := by
    rw [Ideal.mem_span_singleton']
    exact ⟨⟨f * g / C.x i, hfg⟩, Subtype.ext (by simp [xR, div_mul_cancel₀ _ hx0])⟩
  have key : ∀ f (hf : f ∈ C.R), (⟨f, hf⟩ : C.R) ∈ Ideal.span {xR i} → f / C.x i ∈ C.R := by
    intro f hf h
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h
    have ha' : (a : K) * C.x i = f := congrArg Subtype.val ha
    rw [← ha', mul_div_cancel_right₀ _ hx0]; exact a.2
  rcases hprime.mem_or_mem hmem with h | h
  · exact Or.inl (key f hf h)
  · exact Or.inr (key g hg h)

end Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence
