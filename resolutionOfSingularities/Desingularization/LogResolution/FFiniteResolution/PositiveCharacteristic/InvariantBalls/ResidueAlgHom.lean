import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RegularLocalRingQuotient
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LogCoordinates
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegreeTrdegFormula
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras IsLocalRing MvPolynomial
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem isUnitIn_iff_isUnit (R : Subalgebra k K) (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (b := (⟨_, hi⟩ : R)) (Subtype.ext (by simp [h0]))
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2

theorem mem_nonUnitsIn_iff_mem_maximalIdeal (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    (x : K) ∈ nonUnitsIn R ↔ x ∈ maximalIdeal R := by
  simp only [nonUnitsIn, Set.mem_ofPred_eq, isUnitIn_iff_isUnit, SetLike.coe_mem, true_and, mem_maximalIdeal,
    mem_nonunits_iff]

theorem mem_nonUnitsIn_iff_residue_eq_zero (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    (x : K) ∈ nonUnitsIn R ↔ residue R x = 0 := by
  rw [mem_nonUnitsIn_iff_mem_maximalIdeal, residue_eq_zero_iff]

theorem spanIn_image_coe (R : Subalgebra k K) (T : Set R) :
    spanIn R (((↑) : R → K) '' T) = ((↑) : R → K) '' (Ideal.span T : Set R) := by
  unfold spanIn
  have h : (((↑) : R → K)) = (Algebra.linearMap R K : R → K) := rfl
  rw [h, Submodule.span_image, Submodule.map_coe]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) [IsLocalRing R]

theorem hasPDegree_residueField_of_isResiduePBasisLift {d : ℕ} (W : Fin d → K) (hR : IsResiduePBasisLift R W) (hp : 1 < ringExpChar K) :
    HasPDegree (ringExpChar (ResidueField R)) (ResidueField R) d := by
  have he : ringExpChar (ResidueField R) = ringExpChar K := by
    rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k (ResidueField R), Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]
  obtain ⟨hpp, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt (ResidueField R) (he ▸ hp)
  have : Fact (ringExpChar (ResidueField R)).Prime := ⟨hpp⟩
  unfold IsResiduePBasisLift at hR
  rw [← he] at hR
  obtain ⟨hW, h2, h3⟩ := hR
  set p := ringExpChar (ResidueField R) with hpdef
  let w : Fin d → R := fun i => ⟨W i, hW i⟩
  have hres : ∀ c : (Fin d → Fin p) → R, residue R (∑ β, (∏ i, w i ^ (β i : ℕ)) * c β ^ p) =
      ∑ β, (∏ i, residue R (w i) ^ (β i : ℕ)) * residue R (c β) ^ p := fun c => by
    simp only [map_sum, map_mul, map_prod, map_pow]
  have hcoe : ∀ c : (Fin d → Fin p) → R, ((∑ β, (∏ i, w i ^ (β i : ℕ)) * c β ^ p : R) : K) =
      ∑ β, (∏ i, W i ^ (β i : ℕ)) * (c β : K) ^ p := fun c => by
    push_cast [w]
    try rfl
  refine ⟨he ▸ hp, fun i => residue R (w i), fun f => ?_⟩
  obtain ⟨g, rfl⟩ := residue_surjective f
  obtain ⟨c, hcR, hc⟩ := h2 g g.2
  let c' : (Fin d → Fin p) → R := fun β => ⟨c β, hcR β⟩
  have hex : residue R g = ∑ β, (∏ i, residue R (w i) ^ (β i : ℕ)) * residue R (c' β) ^ p := by
    have h0 : ((g - ∑ β, (∏ i, w i ^ (β i : ℕ)) * c' β ^ p : R) : K) ∈ nonUnitsIn R := by
      rw [Subalgebra.coe_sub, hcoe]; exact hc
    rw [mem_nonUnitsIn_iff_residue_eq_zero, map_sub, hres, sub_eq_zero] at h0
    exact h0
  refine ⟨fun β => residue R (c' β), hex, fun b hb => ?_⟩
  choose b' hb' using fun β => residue_surjective (b β)
  funext β
  have hdiff : ((∑ β, (∏ i, w i ^ (β i : ℕ)) * (c' β - b' β) ^ p : R) : K) ∈ nonUnitsIn R := by
    rw [mem_nonUnitsIn_iff_residue_eq_zero, hres]
    simp only [map_sub, sub_pow_char, mul_sub, Finset.sum_sub_distrib, hb']
    rw [← hex, ← hb, sub_self]
  have h4 := h3 (fun β => ((c' β - b' β : R) : K)) (fun β => (c' β - b' β).2) (by rwa [hcoe] at hdiff) β
  rw [mem_nonUnitsIn_iff_residue_eq_zero, map_sub, sub_eq_zero] at h4
  rw [← hb' β, ← h4]

end

theorem logCoord_prime {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hP : LogCharts.DimensionFormulaAtPoint k) {K : Type u} [Field K] [Algebra k K]
    {η : SeminormPoint k K} (C : LogRegularLocalRing η) (i : Fin C.r) :
    ∀ f ∈ C.R, ∀ g ∈ C.R, f * g / C.x i ∈ C.R → f / C.x i ∈ C.R ∨ g / C.x i ∈ C.R := by
  obtain ⟨hloc, -, -, hNoeth, -, -, -⟩ := hB.pt C.pt
  have : IsLocalRing C.R := hB.loc_iff.1 hloc
  have : IsNoetherianRing C.R := hNoeth
  have hxR : ∀ i, C.x i ∈ C.R := fun i => (logCoord_mem_nonUnitsIn C i).1
  have hyR : ∀ j, C.y j ∈ C.R := fun j =>
    (show C.y j ∈ nonUnitsIn C.R by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)).1
  set xR : Fin C.r → C.R := fun i => ⟨C.x i, hxR i⟩
  set yR : Fin C.c → C.R := fun j => ⟨C.y j, hyR j⟩
  set z : Fin (C.r + C.c) → C.R := Fin.append xR yR
  have hzl : ∀ i, z (Fin.castAdd C.c i) = xR i := fun i => Fin.append_left _ _ i
  have hzr : ∀ j, z (Fin.natAdd C.r j) = yR j := fun j => Fin.append_right _ _ j
  have hzm : ∀ j, z j ∈ maximalIdeal C.R := by
    intro j; rw [← mem_nonUnitsIn_iff_mem_maximalIdeal]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) j
    · rw [hzl]; exact logCoord_mem_nonUnitsIn C i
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
      have h1 : (x : K) ∈ nonUnitsIn C.R := (mem_nonUnitsIn_iff_mem_maximalIdeal C.R x).2 hx
      rw [C.maxl, hrange, spanIn_image_coe] at h1
      obtain ⟨x', hx', hxx⟩ := h1
      rwa [← Subtype.coe_injective hxx]
  haveI : Algebra.EssFiniteType k K := by
    obtain ⟨A, hA, -⟩ := C.pt; exact Desingularization.LogResolution.FFiniteRings.PDegree.essFiniteType_of_fg_of_isFractionSubalgebra hA.1 hA.2.1
  haveI : Algebra.EssFiniteType k (ResidueField C.R) := by
    obtain ⟨-, -, -, -, -, -, hess⟩ := hB.pt C.pt
    have : Algebra.FiniteType C.R (ResidueField C.R) :=
      Algebra.FiniteType.of_surjective (Algebra.ofId C.R _) residue_surjective
    have : Algebra.EssFiniteType C.R (ResidueField C.R) := Algebra.EssFiniteType.of_finiteType _ _
    exact Algebra.EssFiniteType.comp k C.R _
  obtain ⟨n, hn⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.exists_trdeg_eq_natCast (k := k) (K := K)
  obtain ⟨h, d', hdim, hd', hsum⟩ := hP K C.R n C.pt hn
  obtain ⟨n1, hn1, e1⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.pDegreeEqTrdegAddPDegree k).hasPDegree_iff_exists_trdeg_eq.1 C.dim
  obtain ⟨n2, hn2, e2⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.pDegreeEqTrdegAddPDegree k).hasPDegree_iff_exists_trdeg_eq.1 (hasPDegree_residueField_of_isResiduePBasisLift C.R C.W C.res C.dim.1)
  have h1 : n1 = n := by exact_mod_cast hn1.symm.trans hn
  have h2 : n2 = d' := by exact_mod_cast hn2.symm.trans hd'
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
  have hprime := RegularLocalQuotient.isPrime_span_singleton z hzm hli (Fin.castAdd C.c i)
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

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord
