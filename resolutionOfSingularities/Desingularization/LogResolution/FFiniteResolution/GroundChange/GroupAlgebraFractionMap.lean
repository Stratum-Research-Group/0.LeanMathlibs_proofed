import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.WeightedFrameDistance
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussSectionOfResidueIndependence
universe u

private theorem Desingularization.LogResolution.completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

private lemma Desingularization.LogResolution.isPBasis_map_ringEquiv (p : ℕ) {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {ι : Type}
    [Fintype ι] [DecidableEq ι] (t : ι → R) (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => e (t i)) := by
  intro f
  obtain ⟨a, ha, hu⟩ := h (e.symm f)
  refine ⟨fun I => e (a I), ?_, fun a' ha' => ?_⟩
  · have := congrArg e ha
    rw [RingEquiv.apply_symm_apply] at this
    show f = ∑ I, (∏ i, e (t i) ^ (I i : ℕ)) * e (a I) ^ p
    rw [this]; simp only [map_sum, map_mul, map_prod, map_pow]
  · have ha'' : f = ∑ I, (∏ i, e (t i) ^ (I i : ℕ)) * a' I ^ p := ha'
    have h1 : e.symm f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * (e.symm (a' I)) ^ p := by
      rw [ha'']; simp only [map_sum, map_mul, map_prod, map_pow, RingEquiv.symm_apply_apply]
    have h2 := hu (fun I => e.symm (a' I)) h1
    funext I
    have h3 : e.symm (a' I) = a I := congrFun h2 I
    rw [← h3, RingEquiv.apply_symm_apply]

private lemma Desingularization.LogResolution.prod_pow_comp_equiv {R : Type u} [CommRing R] {ι ι' : Type} [Fintype ι] [Fintype ι'] (p : ℕ) (σ : ι' ≃ ι)
    (t : ι → R) (I : ι → Fin p) :
    ∏ i', t (σ i') ^ (I (σ i') : ℕ) = ∏ i, t i ^ (I i : ℕ) :=
  Equiv.prod_comp σ (fun i => t i ^ (I i : ℕ))

private lemma Desingularization.LogResolution.isPBasis_comp_equiv (p : ℕ) {R : Type u} [CommRing R] {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (σ : ι' ≃ ι) (t : ι → R) (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i' => t (σ i')) := by
  let E : (ι → Fin p) ≃ (ι' → Fin p) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin p))
  have hE : ∀ I i', E I i' = I (σ i') := fun I i' => by simp [E, Equiv.arrowCongr_apply]
  have hsum : ∀ b : (ι' → Fin p) → R, ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * b I' ^ p =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * b (E I) ^ p := by
    intro b
    rw [← Equiv.sum_comp E]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [hE]
    rw [Desingularization.LogResolution.prod_pow_comp_equiv p σ t I]
  intro f
  obtain ⟨a, ha, hu⟩ := h f
  refine ⟨fun I' => a (E.symm I'), ?_, fun a' ha' => ?_⟩
  · show f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * (a (E.symm I')) ^ p
    rw [hsum (fun I' => a (E.symm I'))]; simpa using ha
  · have ha'' : f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * a' I' ^ p := ha'
    rw [hsum] at ha''
    have h2 := hu (fun I => a' (E I)) ha''
    funext I'
    have h3 := congrFun h2 (E.symm I')
    simp only [Equiv.apply_symm_apply] at h3
    exact h3

private lemma Desingularization.LogResolution.orthogonalMonomials_comp_equiv (p : ℕ) {R : Type u} [NormedField R] {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (σ : ι' ≃ ι) (t : ι → R)
    (h : ∀ (a : (ι → Fin p) → R) (J : ι → Fin p),
      ‖∏ i, t i ^ (J i : ℕ)‖ * ‖a J‖ ^ p ≤ ‖∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p‖)
    (a : (ι' → Fin p) → R) (J : ι' → Fin p) :
    ‖∏ i', t (σ i') ^ (J i' : ℕ)‖ * ‖a J‖ ^ p ≤ ‖∑ I, (∏ i', t (σ i') ^ (I i' : ℕ)) * a I ^ p‖ := by
  let E : (ι → Fin p) ≃ (ι' → Fin p) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin p))
  have hE : ∀ I i', E I i' = I (σ i') := fun I i' => by simp [E, Equiv.arrowCongr_apply]
  have hsum : ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * a I' ^ p =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * a (E I) ^ p := by
    rw [← Equiv.sum_comp E]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [hE]
    rw [Desingularization.LogResolution.prod_pow_comp_equiv p σ t I]
  rw [hsum]
  have h1 := h (fun I => a (E I)) (E.symm J)
  have h2 : ∏ i', t (σ i') ^ (J i' : ℕ) = ∏ i, t i ^ ((E.symm J) i : ℕ) := by
    rw [← Desingularization.LogResolution.prod_pow_comp_equiv p σ t (E.symm J)]
    refine Finset.prod_congr rfl fun i' _ => ?_
    have := hE (E.symm J) i'
    rw [Equiv.apply_symm_apply] at this
    rw [this]
  rw [h2]
  simpa using h1

private lemma Desingularization.LogResolution.subfield_map_closure {A B : Type*} [Field A] [Field B] (f : A →+* B) (s : Set A) :
    (Subfield.closure s).map f = Subfield.closure (f '' s) :=
  le_antisymm (Subfield.map_le_iff_le_comap.2 (Subfield.closure_le.2 fun x hx => Subfield.subset_closure ⟨x, hx, rfl⟩))
    (Subfield.closure_le.2 fun _ ⟨x, hx, hxy⟩ => ⟨x, Subfield.subset_closure hx, hxy⟩)

private lemma Desingularization.LogResolution.finiteDimensional_and_isSeparable_of_separable_generator {E L : Type*} [Field E] [Field L] [Algebra E L] (θ : L) (hs : IsSeparable E θ)
    (htop : ∀ S : Subfield L, Set.range (algebraMap E L) ⊆ S → θ ∈ S → S = ⊤) :
    FiniteDimensional E L ∧ Algebra.IsSeparable E L := by
  haveI : FiniteDimensional E (IntermediateField.adjoin E {θ}) :=
    IntermediateField.adjoin.finiteDimensional hs.isIntegral
  haveI : Algebra.IsSeparable E (IntermediateField.adjoin E {θ}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E L).2 hs
  have h1 : (IntermediateField.adjoin E {θ}).toSubfield = ⊤ :=
    htop _ (fun _ ⟨c, hc⟩ => hc ▸ IntermediateField.algebraMap_mem _ c)
      (IntermediateField.mem_adjoin_simple_self E θ)
  have h2 : IntermediateField.adjoin E {θ} = ⊤ := by
    rw [eq_top_iff]; intro x _
    have : x ∈ (IntermediateField.adjoin E {θ}).toSubfield := by rw [h1]; trivial
    exact this
  let eT : IntermediateField.adjoin E {θ} ≃ₐ[E] L := (IntermediateField.equivOfEq h2).trans IntermediateField.topEquiv
  exact ⟨LinearEquiv.finiteDimensional eT.toLinearEquiv, Algebra.IsSeparable.of_algHom _ _ eT.symm.toAlgHom⟩

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GroupAlgebraFrameReduction
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

section
variable {A B : Type u} [NormedField A] [IsUltrametricDist A] [NormedField B]
  (K : Subfield A) (πA : Multiplicative ℝ →* Aˣ) (πB : Multiplicative ℝ →* Bˣ) (σ : K →+* B)

noncomputable def groupAlgebraHomSource : AddMonoidAlgebra K ℝ →+* A :=
  AddMonoidAlgebra.liftNCRingHom K.subtype ((Units.coeHom A).comp πA) (fun _ _ => Commute.all _ _)

noncomputable def groupAlgebraHomTarget : AddMonoidAlgebra K ℝ →+* B :=
  AddMonoidAlgebra.liftNCRingHom σ ((Units.coeHom B).comp πB) (fun _ _ => Commute.all _ _)

lemma groupAlgebraHomSource_apply (x : AddMonoidAlgebra K ℝ) :
    groupAlgebraHomSource K πA x = ∑ γ ∈ x.coeff.support, ((x.coeff γ : K) : A) * ((πA (Multiplicative.ofAdd γ) : Aˣ) : A) := by
  rfl

lemma groupAlgebraHomTarget_apply (x : AddMonoidAlgebra K ℝ) :
    groupAlgebraHomTarget K πB σ x = ∑ γ ∈ x.coeff.support, σ (x.coeff γ) * ((πB (Multiplicative.ofAdd γ) : Bˣ) : B) := by
  rfl

lemma groupAlgebraHomSource_single (γ : ℝ) (c : K) :
    groupAlgebraHomSource K πA (AddMonoidAlgebra.single γ c) = (c : A) * ((πA (Multiplicative.ofAdd γ) : Aˣ) : A) := by
  show AddMonoidAlgebra.liftNC _ _ _ = _
  rw [AddMonoidAlgebra.liftNC_single]
  rfl

lemma groupAlgebraHomTarget_single (γ : ℝ) (c : K) :
    groupAlgebraHomTarget K πB σ (AddMonoidAlgebra.single γ c) = σ c * ((πB (Multiplicative.ofAdd γ) : Bˣ) : B) := by
  show AddMonoidAlgebra.liftNC _ _ _ = _
  rw [AddMonoidAlgebra.liftNC_single]
  rfl

lemma sum_eq_sum_equivFin {M : Type*} [AddCommMonoid M] (s : Finset ℝ) (h : ℝ → M) :
    ∑ γ ∈ s, h γ = ∑ i : Fin s.card, h ((s.equivFin.symm i : s) : ℝ) := by
  rw [← Finset.sum_coe_sort s]
  exact (Equiv.sum_comp s.equivFin.symm (fun x : s => h x)).symm

variable {K πA πB σ}

lemma norm_groupAlgebraHomSource_eq (hσ : ∀ x, ‖σ x‖ = ‖(x : A)‖) (hGA : IsGaussSection K πA) (hGB : IsGaussSection σ.fieldRange πB)
    (x : AddMonoidAlgebra K ℝ) : ‖groupAlgebraHomSource K πA x‖ = ‖groupAlgebraHomTarget K πB σ x‖ := by
  set s := x.coeff.support
  set γ : Fin s.card → ℝ := fun i => ((s.equivFin.symm i : s) : ℝ) with hγdef
  have hγ : Function.Injective γ := fun i j h => s.equivFin.symm.injective (Subtype.ext h)
  rw [groupAlgebraHomSource_apply, groupAlgebraHomTarget_apply, sum_eq_sum_equivFin s, sum_eq_sum_equivFin s]
  have h1 := hGA s.card (fun i => x.coeff (γ i)) γ hγ
  have h2 := hGB s.card (fun i => ⟨σ (x.coeff (γ i)), x.coeff (γ i), rfl⟩) γ hγ
  calc _ = ⨆ i, ‖((x.coeff (γ i) : K) : A)‖ * Real.exp (γ i) := h1
    _ = ⨆ i, ‖σ (x.coeff (γ i))‖ * Real.exp (γ i) := by simp_rw [hσ]
    _ = _ := h2.symm

lemma groupAlgebraHomSource_eq_iff (hσ : ∀ x, ‖σ x‖ = ‖(x : A)‖) (hGA : IsGaussSection K πA) (hGB : IsGaussSection σ.fieldRange πB)
    (x y : AddMonoidAlgebra K ℝ) : groupAlgebraHomSource K πA x = groupAlgebraHomSource K πA y ↔ groupAlgebraHomTarget K πB σ x = groupAlgebraHomTarget K πB σ y := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, norm_groupAlgebraHomSource_eq hσ hGA hGB, norm_eq_zero, map_sub, sub_eq_zero]

lemma exists_eq_div_of_mem_sup_closure (x : A) (hx : x ∈ K ⊔ Subfield.closure (Set.range fun a => ((πA a : Aˣ) : A))) :
    ∃ f g : AddMonoidAlgebra K ℝ, groupAlgebraHomSource K πA g ≠ 0 ∧ x = groupAlgebraHomSource K πA f / groupAlgebraHomSource K πA g := by
  have hle : K ⊔ Subfield.closure (Set.range fun a => ((πA a : Aˣ) : A)) ≤
      Subfield.closure ((groupAlgebraHomSource K πA).range : Set A) := by
    refine sup_le (fun y hy => Subfield.subset_closure ⟨AddMonoidAlgebra.single 0 ⟨y, hy⟩, ?_⟩)
      (Subfield.closure_le.2 ?_)
    · rw [groupAlgebraHomSource_single]; simp
    · rintro _ ⟨a, rfl⟩
      refine Subfield.subset_closure ⟨AddMonoidAlgebra.single (Multiplicative.toAdd a) 1, ?_⟩
      rw [groupAlgebraHomSource_single]; simp
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (hle hx)
  rw [Subring.closure_eq] at hy hz
  obtain ⟨f, rfl⟩ := hy
  obtain ⟨g, rfl⟩ := hz
  by_cases hg : groupAlgebraHomSource K πA g = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [← hyz, hg]; simp
  · exact ⟨f, g, hg, hyz.symm⟩

section
variable (hσ : ∀ x, ‖σ x‖ = ‖(x : A)‖) (hGA : IsGaussSection K πA) (hGB : IsGaussSection σ.fieldRange πB)
  (L : Subfield A) (hL : ∀ x ∈ L, ∃ f g : AddMonoidAlgebra K ℝ, groupAlgebraHomSource K πA g ≠ 0 ∧ x = groupAlgebraHomSource K πA f / groupAlgebraHomSource K πA g)
include hσ hGA hGB

lemma groupAlgebraHomTarget_ne_zero (g : AddMonoidAlgebra K ℝ) (hg : groupAlgebraHomSource K πA g ≠ 0) : groupAlgebraHomTarget K πB σ g ≠ 0 := by
  rw [← norm_ne_zero_iff, ← norm_groupAlgebraHomSource_eq hσ hGA hGB]; exact norm_ne_zero_iff.2 hg

omit hσ hGA hGB in
noncomputable def fractionMap (x : L) : B :=
  groupAlgebraHomTarget K πB σ (Classical.choose (hL x x.2)) / groupAlgebraHomTarget K πB σ (Classical.choose (Classical.choose_spec (hL x x.2)))

lemma fractionMap_eq_div (x : L) (f g : AddMonoidAlgebra K ℝ) (hg : groupAlgebraHomSource K πA g ≠ 0) (hx : (x : A) = groupAlgebraHomSource K πA f / groupAlgebraHomSource K πA g) :
    fractionMap (πB := πB) (σ := σ) L hL x = groupAlgebraHomTarget K πB σ f / groupAlgebraHomTarget K πB σ g := by
  obtain ⟨hg0, hx0⟩ := Classical.choose_spec (Classical.choose_spec (hL x x.2))
  set f0 := Classical.choose (hL x x.2)
  set g0 := Classical.choose (Classical.choose_spec (hL x x.2))
  show groupAlgebraHomTarget K πB σ f0 / groupAlgebraHomTarget K πB σ g0 = _
  have hx1 : groupAlgebraHomSource K πA f / groupAlgebraHomSource K πA g = groupAlgebraHomSource K πA f0 / groupAlgebraHomSource K πA g0 := hx.symm.trans hx0
  have h1 : groupAlgebraHomSource K πA (f * g0) = groupAlgebraHomSource K πA (f0 * g) := by
    rw [map_mul, map_mul]; exact (div_eq_div_iff hg hg0).1 hx1
  rw [groupAlgebraHomSource_eq_iff hσ hGA hGB, map_mul, map_mul] at h1
  rw [div_eq_div_iff (groupAlgebraHomTarget_ne_zero hσ hGA hGB g0 hg0) (groupAlgebraHomTarget_ne_zero hσ hGA hGB g hg)]
  exact h1.symm

noncomputable def fractionRingHom : L →+* B where
  toFun := fractionMap (πB := πB) (σ := σ) L hL
  map_one' := by
    rw [fractionMap_eq_div hσ hGA hGB L hL 1 1 1 (by simp) (by simp)]; simp
  map_mul' := fun x y => by
    obtain ⟨f, g, hg, hx⟩ := hL x x.2
    obtain ⟨f', g', hg', hy⟩ := hL y y.2
    rw [fractionMap_eq_div hσ hGA hGB L hL x f g hg hx, fractionMap_eq_div hσ hGA hGB L hL y f' g' hg' hy,
      fractionMap_eq_div hσ hGA hGB L hL (x * y) (f * f') (g * g') (by rw [map_mul]; exact mul_ne_zero hg hg')
        (by rw [Subfield.coe_mul, hx, hy, map_mul, map_mul, div_mul_div_comm])]
    rw [map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [fractionMap_eq_div hσ hGA hGB L hL 0 0 1 (by simp) (by simp)]; simp
  map_add' := fun x y => by
    obtain ⟨f, g, hg, hx⟩ := hL x x.2
    obtain ⟨f', g', hg', hy⟩ := hL y y.2
    have hB := groupAlgebraHomTarget_ne_zero hσ hGA hGB g hg
    have hB' := groupAlgebraHomTarget_ne_zero hσ hGA hGB g' hg'
    rw [fractionMap_eq_div hσ hGA hGB L hL x f g hg hx, fractionMap_eq_div hσ hGA hGB L hL y f' g' hg' hy,
      fractionMap_eq_div hσ hGA hGB L hL (x + y) (f * g' + f' * g) (g * g') (by rw [map_mul]; exact mul_ne_zero hg hg')
        (by rw [Subfield.coe_add, hx, hy, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hg hg']; ring)]
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hB hB']
    ring

lemma norm_fractionRingHom (x : L) : ‖fractionRingHom hσ hGA hGB L hL x‖ = ‖(x : A)‖ := by
  obtain ⟨f, g, hg, hx⟩ := hL x x.2
  show ‖fractionMap (πB := πB) (σ := σ) L hL x‖ = _
  rw [fractionMap_eq_div hσ hGA hGB L hL x f g hg hx, hx, norm_div, norm_div, norm_groupAlgebraHomSource_eq hσ hGA hGB,
    norm_groupAlgebraHomSource_eq hσ hGA hGB]

end
end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GroupAlgebraFrameReduction

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GroupAlgebraFrameReduction
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {κ : Type u} [Field κ] {m : ℕ}

private lemma totalDegree_sum_C_mul_X_le_one {R : Type u} [CommRing R] (g : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    (∑ l, C (g a l) * X l : MvPolynomial (Fin m) R).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  rw [X]
  exact (totalDegree_monomial_le _ _).trans (by simp)

private lemma totalDegree_linearSubst_le {R : Type u} [CommRing R] (g : Matrix (Fin m) (Fin m) R) (G : MvPolynomial (Fin m) R) :
    (linearSubst g G).totalDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun μ hμ => ?_
  rw [linearSubst, aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ a ∈ μ.support, ((∑ l, C (g a l) * X l : MvPolynomial (Fin m) R) ^ μ a).totalDegree
      ≤ ∑ a ∈ μ.support, μ a * 1 :=
        Finset.sum_le_sum fun a _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_sum_C_mul_X_le_one g a))
    _ = μ.degree := by simp only [mul_one]; rfl
    _ ≤ G.totalDegree := le_totalDegree hμ

end

section
variable {κ : Type u} [Field κ] {m : ℕ}

private lemma polynomialC_comp_algebraMap_eq : (Polynomial.C.comp (algebraMap κ (SeparableClosure κ)) : κ →+* (Polynomial (SeparableClosure κ))) = algebraMap κ (Polynomial (SeparableClosure κ)) := by
  ext c
  simp [Polynomial.algebraMap_apply]

private lemma coeff_sum_monomial_coeff {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R → S) (hf : f 0 = 0)
    (H : MvPolynomial (Fin m) R) (μ : Fin m →₀ ℕ) :
    coeff μ (∑ ν ∈ H.support, MvPolynomial.monomial ν (f (coeff ν H))) = f (coeff μ H) := by
  rw [coeff_sum, Finset.sum_eq_single μ]
  · simp [coeff_monomial]
  · intro ν _ hν; simp [coeff_monomial, hν]
  · intro hμ; rw [notMem_support_iff.1 hμ, hf]; simp

variable {ι : Type*} [DecidableEq ι] (e : _root_.Module.Basis ι κ (Polynomial (SeparableClosure κ)))

private noncomputable def coeffwiseBasisCoord (i : ι) : MvPolynomial (Fin m) (Polynomial (SeparableClosure κ)) →+ MvPolynomial (Fin m) κ where
  toFun H := ∑ μ ∈ H.support, MvPolynomial.monomial μ (e.repr (coeff μ H) i)
  map_zero' := by simp
  map_add' H₁ H₂ := by
    ext μ
    rw [MvPolynomial.coeff_add_apply, coeff_sum_monomial_coeff (fun c => e.repr c i) (by simp), coeff_sum_monomial_coeff (fun c => e.repr c i) (by simp),
      coeff_sum_monomial_coeff (fun c => e.repr c i) (by simp), MvPolynomial.coeff_add_apply, map_add, Finsupp.add_apply]

private lemma coeff_basisComponent (i : ι) (H : MvPolynomial (Fin m) (Polynomial (SeparableClosure κ))) (μ : Fin m →₀ ℕ) :
    coeff μ (coeffwiseBasisCoord e i H) = e.repr (coeff μ H) i := by
  exact coeff_sum_monomial_coeff (fun c => e.repr c i) (by simp) H μ

private lemma basisComponent_smul_map (i : ι) (r : (Polynomial (SeparableClosure κ))) (w : MvPolynomial (Fin m) κ) :
    coeffwiseBasisCoord e i (r • map (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) w) = e.repr r i • w := by
  ext μ
  rw [coeff_basisComponent, AddMonoidAlgebra.coeff_smul_apply, coeff_map, polynomialC_comp_algebraMap_eq, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_eq_mul, mul_comm r,
    ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_comm _ _

private lemma totalDegree_basisComponent_le (i : ι) (H : MvPolynomial (Fin m) (Polynomial (SeparableClosure κ))) : (coeffwiseBasisCoord e i H).totalDegree ≤ H.totalDegree := by
  have hsub : (coeffwiseBasisCoord e i H).support ⊆ H.support := by
    intro μ hμ
    rw [mem_support_iff, coeff_basisComponent] at hμ
    rw [mem_support_iff]
    intro h; rw [h] at hμ; simp at hμ
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono hsub

private lemma eq_sum_basis_smul_map_basisComponent (H : MvPolynomial (Fin m) (Polynomial (SeparableClosure κ))) :
    H = ∑ i ∈ H.support.biUnion (fun μ => (e.repr (coeff μ H)).support),
      e i • map (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) (coeffwiseBasisCoord e i H) := by
  refine MvPolynomial.ext _ _ fun μ => ?_
  rw [coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_map, coeff_basisComponent, polynomialC_comp_algebraMap_eq, smul_eq_mul]
  have hc : ∀ i, e i * algebraMap κ (Polynomial (SeparableClosure κ)) (e.repr (coeff μ H) i) = e.repr (coeff μ H) i • e i := fun i => by
    rw [Algebra.smul_def, mul_comm]
  simp only [hc]
  by_cases hμ : μ ∈ H.support
  · have hsub : (e.repr (coeff μ H)).support ⊆ H.support.biUnion (fun μ => (e.repr (coeff μ H)).support) :=
      Finset.subset_biUnion_of_mem (fun μ => (e.repr (coeff μ H)).support) hμ
    rw [← Finset.sum_subset hsub (fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, zero_smul])]
    have := e.linearCombination_repr (coeff μ H)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
    exact this.symm
  · rw [notMem_support_iff.1 hμ]
    simp

end

section
variable {κ : Type u} [Field κ] {m : ℕ}

private lemma map_mem_spanMap_of_mem_span (J : Set (MvPolynomial (Fin m) κ)) (w : MvPolynomial (Fin m) κ)
    (hw : w ∈ Submodule.span κ J) :
    map (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) w ∈
      Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) J := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hx

private lemma basisComponent_mem_span {ι : Type*} [DecidableEq ι] (e : _root_.Module.Basis ι κ (Polynomial (SeparableClosure κ))) (i : ι)
    (J' : Set (MvPolynomial (Fin m) κ)) (H : MvPolynomial (Fin m) (Polynomial (SeparableClosure κ)))
    (hH : H ∈ Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) J') :
    coeffwiseBasisCoord e i H ∈ Submodule.span κ J' := by
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 hH
  rw [map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  obtain ⟨w, hw, hwg⟩ := (g k).2
  have h1 : ((g k : MvPolynomial (Fin m) (Polynomial (SeparableClosure κ)))) =
      map (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) w := hwg.symm
  rw [h1, basisComponent_smul_map]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hw)

private lemma mem_spanMap_of_totalDegree_le (J J' : Set (MvPolynomial (Fin m) κ)) (d : ℕ)
    (htr : ∀ G ∈ Submodule.span κ J', G.totalDegree ≤ d → G ∈ Submodule.span κ J)
    (H : MvPolynomial (Fin m) (Polynomial (SeparableClosure κ)))
    (hH : H ∈ Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) J')
    (hd : H.totalDegree ≤ d) : H ∈ Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) J := by
  classical
  let e := Module.Free.chooseBasis κ (Polynomial (SeparableClosure κ))
  rw [eq_sum_basis_smul_map_basisComponent e H]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (map_mem_spanMap_of_mem_span J _ (htr _ (basisComponent_mem_span e i J' H hH) ((totalDegree_basisComponent_le e i H).trans hd)))

private lemma totalDegree_le_of_mem_spanMap {R : Type u} [CommRing R] (ψ : κ →+* R) (J : Set (MvPolynomial (Fin m) κ)) (d : ℕ)
    (hJ : ∀ G ∈ J, G.totalDegree ≤ d) (G : MvPolynomial (Fin m) R) (hG : G ∈ Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap ψ J) :
    G.totalDegree ≤ d := by
  have h : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap ψ J ≤ restrictTotalDegree (Fin m) R d := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    refine (mem_restrictTotalDegree _ _ _).2 (le_trans ?_ (hJ w hw))
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (support_map_subset ψ w)
  exact (mem_restrictTotalDegree _ _ _).1 (h hG)

theorem isWound_of_span_totalDegree_le (J J' : Set (MvPolynomial (Fin m) κ)) (d : ℕ) (hW : IsWound J) (hsub : J ⊆ J')
    (hdeg : ∀ G ∈ J, G.totalDegree ≤ d)
    (htr : ∀ G ∈ Submodule.span κ J', G.totalDegree ≤ d → G ∈ Submodule.span κ J) : IsWound J' := by
  intro γ hγ h0
  refine hW γ ⟨hγ.1, fun G hG => ?_⟩ h0
  have hG' : G ∈ Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap (Polynomial.C.comp (algebraMap κ (SeparableClosure κ))) J' :=
    Submodule.span_mono (Set.image_mono hsub) hG
  exact mem_spanMap_of_totalDegree_le J J' d htr _ (hγ.2 G hG') ((totalDegree_linearSubst_le γ G).trans (totalDegree_le_of_mem_spanMap _ J d hdeg G hG))

end

section
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

theorem mem_frameReduction_of_mem_span (M : Matrix (Fin m) (Fin m) E) (I : Set (MvPolynomial (Fin m) E)) (Gb : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E))
    (hGb : Gb ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField E) (frameReduction M I)) : Gb ∈ frameReduction M I := by
  induction hGb using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨0, by rw [map_zero]; exact zero_mem _, fun J => ⟨0, by simp, by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨G₁, hG₁, hR₁⟩ := hx
    obtain ⟨G₂, hG₂, hR₂⟩ := hy
    refine ⟨G₁ + G₂, by rw [map_add]; exact add_mem hG₁ hG₂, fun J => ?_⟩
    obtain ⟨a₁, ha₁, hr₁⟩ := hR₁ J
    obtain ⟨a₂, ha₂, hr₂⟩ := hR₂ J
    refine ⟨a₁ + a₂, ?_, ?_⟩
    · rw [MvPolynomial.coe_add, map_add, ← ha₁, ← ha₂]; rfl
    · rw [map_add, hr₁, hr₂, MvPolynomial.coeff_add_apply]
  | smul c x _ hx =>
    obtain ⟨G, hG, hR⟩ := hx
    obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨(c' : E) • G, by rw [map_smul]; exact Submodule.smul_mem _ _ hG, fun J => ?_⟩
    obtain ⟨a, ha, hr⟩ := hR J
    refine ⟨c' * a, ?_, ?_⟩
    · rw [MvPolynomial.coe_smul, map_smul, ← ha, smul_eq_mul]; rfl
    · rw [map_mul, hr, MvPolynomial.coeff_smul, smul_eq_mul]

end

theorem isWound_image_rename_cast {κ : Type u} [Field κ] {m m' : ℕ} (h : m = m') (J : Set (MvPolynomial (Fin m) κ))
    (hJ : IsWound J) : IsWound (MvPolynomial.rename (Fin.cast h) '' J) := by
  subst h
  have hc : (Fin.cast (rfl : m = m)) = id := funext fun a => Fin.ext rfl
  rw [hc, MvPolynomial.rename_id, AlgHom.coe_id, Set.image_id]
  exact hJ

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GroupAlgebraFrameReduction

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GroupAlgebraFrameReduction

theorem gaussExtensionIsometricEmbedding : GaussExtensionIsometricEmbedding.{u} := by
  intro A B _ _ _ _ _ K πA πB σ hσ _ _ hGA hGB
  set L := K ⊔ Subfield.closure (Set.range fun a => ((πA a : Aˣ) : A)) with hLdef
  have hL : ∀ x ∈ L, ∃ f g : AddMonoidAlgebra K ℝ, groupAlgebraHomSource K πA g ≠ 0 ∧ x = groupAlgebraHomSource K πA f / groupAlgebraHomSource K πA g :=
    fun x hx => exists_eq_div_of_mem_sup_closure x hx
  let ψ : L →+* B := fractionRingHom hσ hGA hGB L hL
  have hψn : ∀ x, ‖ψ x‖ = ‖(x : A)‖ := norm_fractionRingHom hσ hGA hGB L hL
  let i : L →+* L.topologicalClosure := Subfield.inclusion (Subfield.le_topologicalClosure L)
  have ue : IsUniformInducing i := by
    have h : IsUniformInducing ((Subtype.val : L.topologicalClosure → A) ∘ i) :=
      isUniformEmbedding_subtype_val.isUniformInducing
    exact (isUniformEmbedding_subtype_val.isUniformInducing).of_comp_iff.1 h
  have dr : DenseRange i := by
    intro y
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    rw [Set.mem_preimage]
    refine closure_mono ?_ (show (y : A) ∈ closure (L : Set A) from y.2)
    intro z hz
    exact ⟨i ⟨z, hz⟩, ⟨_, rfl⟩, rfl⟩
  have hf : UniformContinuous ψ := (AddMonoidHomClass.isometry_of_norm ψ hψn).uniformContinuous
  have hcont := (uniformContinuous_uniformly_extend ue dr hf).continuous
  have hext : ∀ z : L, IsDenseInducing.extendRingHom ue dr hf (i z) = ψ z := fun z =>
    (ue.isDenseInducing dr).extend_eq hf.continuous z
  refine ⟨IsDenseInducing.extendRingHom ue dr hf, fun y => ⟨?_, fun x hx => ?_, fun a ha => ?_⟩⟩
  · refine DenseRange.induction_on dr y (isClosed_eq (continuous_norm.comp hcont)
      (continuous_norm.comp continuous_subtype_val)) fun z => ?_
    rw [hext]; exact hψn z
  · have hxL : (x : A) ∈ L := (le_sup_left : K ≤ L) x.2
    have hy : y = i ⟨x, hxL⟩ := Subtype.ext hx
    rw [hy, hext]
    show fractionMap (πB := πB) (σ := σ) L hL _ = _
    rw [fractionMap_eq_div hσ hGA hGB L hL _ (AddMonoidAlgebra.single 0 x) 1 (by simp) (by simp [groupAlgebraHomSource_single])]
    simp [groupAlgebraHomTarget_single]
  · have haL : ((πA a : Aˣ) : A) ∈ L :=
      (le_sup_right : Subfield.closure _ ≤ L) (Subfield.subset_closure ⟨a, rfl⟩)
    have hy : y = i ⟨_, haL⟩ := Subtype.ext ha
    rw [hy, hext]
    show fractionMap (πB := πB) (σ := σ) L hL _ = _
    rw [fractionMap_eq_div hσ hGA hGB L hL _ (AddMonoidAlgebra.single (Multiplicative.toAdd a) 1) 1 (by simp)
      (by simp [groupAlgebraHomSource_single])]
    simp [groupAlgebraHomTarget_single]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsGaussGeneratorsOfSeparableExtension : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η n t j hj} s e' Y => e' = 0 → j = s → j < n →
  ∀ (B K₂ : Subfield Y.T.K') (θ : Y.T.K'),
    (B : Set Y.T.K') = closure ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
      {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) : Set Y.T.K')) →
    IsClosed (K₂ : Set Y.T.K') → IsSeparable B θ → K₂ = B ⊔ Subfield.closure {θ} →
    (∀ x ∈ G.kap, ∃ y ∈ K₂, (y : P) = η x) →
    (∃ tK2 : Fin j → K₂, (∀ a, ((tK2 a : Y.T.K') : P) = η (t (Fin.castLE hj a))) ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK2 ∧
        ∀ (c : (Fin j → Fin p) → K₂) (J : Fin j → Fin p),
          ‖monomial p (fun i => ((tK2 i : Y.T.K') : P)) J‖ * ‖((c J : Y.T.K') : P)‖ ^ p ≤
            ‖∑ I, monomial p (fun i => ((tK2 i : Y.T.K') : P)) I * ((c I : Y.T.K') : P) ^ p‖) →
    ∃ (F' : Subfield Y.T.K') (r : ℕ) (x'' : Fin r → Y.T.K'), F' ≤ K₂ ∧ (∀ l, x'' l ∈ K₂) ∧
      (∀ f ∈ F', f ≠ 0 → ‖f‖ = 1) ∧
      (∀ (N : ℕ) (f : Fin N → F') (b : Fin N → Fin r → ℤ), Function.Injective b →
        ‖∑ i, (f i : Y.T.K') * intMonomial x'' (b i)‖ = ⨆ i, ‖(f i : Y.T.K')‖ * ‖intMonomial x'' (b i)‖) ∧
      (∀ b : Fin r → ℤ, ‖intMonomial x'' b‖ = 1 → b = 0) ∧
      ∀ y ∈ K₂, ∀ ε > 0, ∃ z ∈ Subfield.closure ((F' : Set Y.T.K') ∪ Set.range x''), ‖y - z‖ < ε

set_option maxHeartbeats 1000000 in
theorem existsGaussGeneratorsOfSeparableExtension_of_residueValueBasis [CharP k p] (hResidueValueBasis : ExistsResidueValueBasisOfOrthogonalMonomials.{u} p) (hXL : ExistsGaussLayoutIndependentValues k p) : ExistsGaussGeneratorsOfSeparableExtension k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hjn B K₂ θ hB hcl hsep hK₂ hkap h5
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI hK'c : CompleteSpace Y.T.K' := Desingularization.LogResolution.completeSpace_of_sphericallyComplete Y.T.sph
  obtain ⟨tK2, htK2⟩ := h5
  haveI hKtc : CompleteSpace K₂ := hcl.completeSpace_coe
  set f₂ : K₂ →+* P := Y.T.K'.subtype.comp K₂.subtype with hf₂
  haveI : CharP K₂ p := (RingHom.charP_iff_charP f₂ p).2 inferInstance
  have hf₂n : ∀ y : K₂, ‖f₂ y‖ = ‖y‖ := fun y => rfl
  obtain ⟨d0, r, hsd, hgs, hind⟩ := hXL K P v G η n t s e' j hj hη hF hsj Y he hjs hjn
  have hj' : j = G.e + d0 + r := hjs.trans hsd
  have hGs : ∀ i : Fin G.e, (G.s i : K) = extendByZero t i := by
    intro i
    obtain ⟨e0, d0', r', he0, -, -, hsI, -⟩ := hF.lay
    have h1 := hsI i
    have h2 : (i : ℕ) < e0 := by omega
    rw [if_pos h2] at h1
    exact h1
  have htK2η : ∀ (m : ℕ) (hm : m < j), f₂ (tK2 ⟨m, hm⟩) = η (extendByZero t m) := by
    intro m hm
    have h1 := htK2.1 ⟨m, hm⟩
    have h2 : extendByZero t m = t (Fin.castLE hj ⟨m, hm⟩) := by
      unfold extendByZero; rw [dif_pos (by omega)]; rfl
    rw [h2]; exact h1
  have hmemR : ∀ c : G.kap, η (c : K) ∈ f₂.fieldRange := fun c => by
    obtain ⟨y, hy, hyη⟩ := hkap c c.2
    exact ⟨⟨y, hy⟩, hyη⟩
  let ηk : G.kap →+* P := η.toRingHom.comp G.kap.subtype
  let ψ : G.kap →+* K₂ := (f₂.rangeRestrictFieldEquiv.symm : f₂.fieldRange →+* K₂).comp
    (ηk.codRestrict f₂.fieldRange hmemR)
  have hψ : ∀ c, f₂ (ψ c) = η c := fun c =>
    RingHom.rangeRestrictFieldEquiv_apply_symm_apply f₂ ⟨η c, hmemR c⟩
  let κ : Subfield K₂ := ψ.fieldRange
  let sκ : Fin G.e → κ := fun i => ⟨ψ (G.s i), G.s i, rfl⟩
  have hspb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p sκ := by
    have h := Desingularization.LogResolution.isPBasis_map_ringEquiv p ψ.rangeRestrictFieldEquiv G.s G.pb
    have h2 : (fun i => ψ.rangeRestrictFieldEquiv (G.s i)) = sκ := funext fun i => Subtype.ext rfl
    rw [h2] at h; exact h
  have hκ1 : ∀ x ∈ κ, x ≠ 0 → ‖x‖ = 1 := by
    rintro _ ⟨c, rfl⟩ hc
    rw [← hf₂n, hψ, hη]
    have h1 := G.triv c c.2 (fun h0 => hc (by rw [show c = 0 from Subtype.ext h0, map_zero]))
    rw [h1, NNReal.coe_one]
  let W : Fin d0 → K₂ := fun i => tK2 ⟨G.e + i, by omega⟩
  let x' : Fin r → K₂ := fun i => tK2 ⟨G.e + d0 + i, by omega⟩
  let σ : Fin G.e ⊕ Fin d0 ⊕ Fin r ≃ Fin j :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by omega)))
  have hσ1 : ∀ i, ((σ (Sum.inl i)) : ℕ) = i := fun i => by simp [σ]
  have hσ2 : ∀ i, ((σ (Sum.inr (Sum.inl i))) : ℕ) = G.e + i := fun i => by simp [σ]
  have hσ3 : ∀ i, ((σ (Sum.inr (Sum.inr i))) : ℕ) = G.e + d0 + i := fun i => by simp [σ]; omega
  have hu : (Sum.elim (fun i => (sκ i : K₂)) (Sum.elim W x')) = fun z => tK2 (σ z) := by
    funext z
    rcases z with i | i | i
    · apply f₂.injective
      have h1 : f₂ (tK2 (σ (Sum.inl i))) = η (extendByZero t i) := by
        rw [show σ (Sum.inl i) = ⟨i, by omega⟩ from Fin.ext (hσ1 i)]; exact htK2η _ _
      rw [h1, ← hGs]; exact hψ _
    · exact congrArg tK2 (Fin.ext (hσ2 i).symm)
    · exact congrArg tK2 (Fin.ext (hσ3 i).symm)
  have hpbU : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim (fun i => (sκ i : K₂)) (Sum.elim W x')) := by
    rw [hu]; exact Desingularization.LogResolution.isPBasis_comp_equiv p σ tK2 htK2.2.1
  have hO : ∀ (c : (Fin j → Fin p) → K₂) (J : Fin j → Fin p),
      ‖∏ i, tK2 i ^ (J i : ℕ)‖ * ‖c J‖ ^ p ≤ ‖∑ I, (∏ i, tK2 i ^ (I i : ℕ)) * c I ^ p‖ := by
    intro c J
    have h := htK2.2.2 c J
    rw [← hf₂n, ← hf₂n, ← hf₂n]
    simpa [monomial, map_prod, map_pow, map_sum, map_mul, f₂] using h
  have hortU : ∀ (a : (Fin G.e ⊕ Fin d0 ⊕ Fin r → Fin p) → K₂) (J : Fin G.e ⊕ Fin d0 ⊕ Fin r → Fin p),
      ‖monomial p (Sum.elim (fun i => (sκ i : K₂)) (Sum.elim W x')) J‖ * ‖a J‖ ^ p ≤
        ‖∑ I, monomial p (Sum.elim (fun i => (sκ i : K₂)) (Sum.elim W x')) I * a I ^ p‖ := by
    intro a J
    rw [hu]
    exact Desingularization.LogResolution.orthogonalMonomials_comp_equiv p σ tK2 hO a J
  have hzx : ∀ b : Fin r → ℤ, f₂ (intMonomial x' b) = ∏ l : Fin r, η (extendByZero t (G.e + d0 + (l : ℕ))) ^ b l := by
    intro b
    simp only [intMonomial, map_prod, map_zpow₀]
    exact Finset.prod_congr rfl fun l _ => by rw [htK2η]
  have hzind : ∀ b : Fin r → ℤ, ‖intMonomial x' b‖ = 1 → b = 0 := by
    intro b hb
    rw [← hf₂n, hzx] at hb
    exact hind b hb
  have hWη : ∀ l : Fin d0, f₂ (W l) = η (extendByZero t (G.e + (l : ℕ))) := fun l => htK2η _ _
  have hxη : ∀ l : Fin r, f₂ (x' l) = η (extendByZero t (G.e + d0 + (l : ℕ))) := fun l => htK2η _ _
  have hGU : ∀ (N : ℕ) (cf : Fin N → κ) (a : Fin N → Fin d0 → ℕ) (b : Fin N → Fin r → ℕ),
      Function.Injective (fun i => (a i, b i)) →
      ‖∑ i, (cf i : K₂) * (∏ l, W l ^ a i l) * ∏ l, x' l ^ b i l‖ =
        ⨆ i, ‖(cf i : K₂)‖ * ‖∏ l, x' l ^ b i l‖ := by
    intro N cf a b hab
    choose c hc using fun i => (cf i).2
    have h := hgs N c a b hab
    have e1 : ∀ i, f₂ (cf i : K₂) = η (c i) := fun i => by rw [← hc i]; exact hψ _
    simp only [← hf₂n, map_sum, map_mul, map_prod, map_pow, e1, hWη, hxη]
    exact h
  have hθK : θ ∈ K₂ := by rw [hK₂]; exact (le_sup_right : Subfield.closure {θ} ≤ B ⊔ _) (Subfield.subset_closure rfl)
  have hBK : B ≤ K₂ := by rw [hK₂]; exact le_sup_left
  let Bt : Subfield K₂ := B.comap K₂.subtype
  have hZS : K₂.subtype '' ((κ : Set K₂) ∪ Set.range W ∪ Set.range x') =
      ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
        {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz with (⟨c, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact Or.inl ⟨c, c.2, hψ c⟩
      · exact Or.inr ⟨⟨G.e + i, by omega⟩, show G.e ≤ G.e + (i : ℕ) by omega, show G.e + (i : ℕ) < s by omega, htK2.1 _⟩
      · exact Or.inr ⟨⟨G.e + d0 + i, by omega⟩, show G.e ≤ G.e + d0 + (i : ℕ) by omega,
          show G.e + d0 + (i : ℕ) < s by omega, htK2.1 _⟩
    · rintro (⟨x, hx, hxy⟩ | ⟨i, hi1, hi2, hiy⟩)
      · exact ⟨ψ ⟨x, hx⟩, Or.inl (Or.inl ⟨⟨x, hx⟩, rfl⟩), Subtype.ext ((hψ _).trans hxy.symm)⟩
      · have hy : K₂.subtype (tK2 i) = y := Subtype.ext ((htK2.1 i).trans hiy.symm)
        by_cases hi3 : (i : ℕ) < G.e + d0
        · refine ⟨W ⟨i - G.e, by omega⟩, Or.inl (Or.inr ⟨_, rfl⟩), ?_⟩
          rw [← hy]; exact congrArg _ (congrArg tK2 (Fin.ext (by simp; omega)))
        · refine ⟨x' ⟨i - G.e - d0, by omega⟩, Or.inr ⟨_, rfl⟩, ?_⟩
          rw [← hy]; exact congrArg _ (congrArg tK2 (Fin.ext (by simp; omega)))
  have hBt : (Bt : Set K₂) = closure ((Subfield.closure ((κ : Set K₂) ∪ Set.range W ∪ Set.range x')) : Set K₂) := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    have h1 := Desingularization.LogResolution.subfield_map_closure K₂.subtype ((κ : Set K₂) ∪ Set.range W ∪ Set.range x')
    rw [hZS] at h1
    have h2 : Subtype.val '' ((Subfield.closure ((κ : Set K₂) ∪ Set.range W ∪ Set.range x')) : Set K₂) =
        ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
        {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) :
          Subfield Y.T.K') : Set Y.T.K') := by
      rw [← h1]; rfl
    rw [h2, ← hB]; rfl
  let θ' : K₂ := ⟨θ, hθK⟩
  let φ : B →+* Bt :=
    { toFun := fun b => ⟨⟨b, hBK b.2⟩, b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hroot : Polynomial.aeval θ' ((minpoly B θ).map φ) = 0 := by
    apply K₂.subtype.injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    have h1 : K₂.subtype.comp ((algebraMap Bt K₂).comp φ) = algebraMap B Y.T.K' := by ext; rfl
    rw [h1, ← Polynomial.aeval_def]
    exact minpoly.aeval B θ
  have hsep' : IsSeparable Bt θ' :=
    Polynomial.Separable.of_dvd ((show (minpoly B θ).Separable from hsep).map) (minpoly.dvd Bt θ' hroot)
  have hFS := Desingularization.LogResolution.finiteDimensional_and_isSeparable_of_separable_generator θ' hsep' (by
    intro S hS hθS
    rw [eq_top_iff]
    intro x _
    have hL : B ⊔ Subfield.closure {θ} ≤ S.map K₂.subtype := by
      refine sup_le ?_ ((Subfield.closure_le).2 ?_)
      · intro b hb
        exact ⟨⟨b, hBK hb⟩, hS ⟨⟨⟨b, hBK hb⟩, hb⟩, rfl⟩, rfl⟩
      · rintro _ rfl
        exact ⟨θ', hθS, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hL (show (x : Y.T.K') ∈ B ⊔ Subfield.closure {θ} by rw [← hK₂]; exact x.2)
    have : z = x := Subtype.ext hzx
    rw [← this]; exact hz)
  obtain ⟨F', r', x'', hF'1, hx0, hmax, hind'', hval, hdense⟩ :=
    hResidueValueBasis K₂ κ G.e d0 r sκ W x' hκ1 hspb hpbU hortU hzind hGU Bt hBt hFS.1 hFS.2
  let g : K₂ →+* Y.T.K' := K₂.subtype
  have hgn : ∀ y : K₂, ‖g y‖ = ‖y‖ := fun y => rfl
  have hzg : ∀ b, g (intMonomial x'' b) = intMonomial (fun l => g (x'' l)) b := fun b => by simp only [intMonomial, map_prod, map_zpow₀]
  refine ⟨F'.map g, r', fun l => g (x'' l), ?_, fun l => (x'' l).2, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩; exact y.2
  · rintro _ ⟨y, hy, rfl⟩ h0
    rw [hgn]; exact hF'1 y hy (fun h => h0 (by rw [h, map_zero]))
  · intro N f b hb
    choose c hc using fun i => (f i).2
    have h := hmax N (fun i => ⟨c i, (hc i).1⟩) b hb
    have e1 : ∀ i, (f i : Y.T.K') = g (c i) := fun i => (hc i).2.symm
    simp only [e1, ← hzg, ← map_mul, ← map_sum, hgn]
    exact h
  · intro b h; exact hind'' b (by rw [← hgn, hzg]; exact h)
  · intro y hy ε hε
    obtain ⟨z, hz, hzε⟩ := hdense ⟨y, hy⟩ ε hε
    refine ⟨g z, ?_, ?_⟩
    · have h1 : g z ∈ (Subfield.closure ((F' : Set K₂) ∪ Set.range x'')).map g := ⟨z, hz, rfl⟩
      rw [Desingularization.LogResolution.subfield_map_closure, Set.image_union, ← Set.range_comp] at h1
      exact h1
    · have : y - g z = g (⟨y, hy⟩ - z) := by rw [map_sub]; rfl
      rw [this, hgn]; exact hzε

def ExistsBoundedDegreeLiftOfReducedIdeal : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η n t j hj} s e' Y => e' = 0 → j = s → j < n →
  DeckTransformProperties Y.S₀ hj → ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound →
    ∀ (B K₂ : Subfield Y.T.K') (θ : Y.T.K') (aK : Matrix (Fin F.M1) (Fin F.M) Y.T.K'),
      (∀ r l, (aK r l : P) = F.a r l) →
      (B : Set Y.T.K') = closure ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
        {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) : Set Y.T.K')) →
      IsClosed (K₂ : Set Y.T.K') → IsSeparable B θ → K₂ = B ⊔ Subfield.closure {θ} →
      (∀ x ∈ G.kap, ∃ y ∈ K₂, (y : P) = η x) → (∀ r l, aK r l ∈ K₂) →
      ∀ AK : Matrix (Fin F.M) (Fin F.M) Y.T.K', (∀ a l, (AK a l : P) = F.A a l) →
        ∃ I₂ : Set (MvPolynomial (Fin F.M) K₂), TotalDegreeBounded I₂ ∧
          (∀ Gb ∈ Δ.Fr.Ibar, MvPolynomial.rename (Fin.cast Δ.em) Gb ∈ frameReduction AK (MvPolynomial.map K₂.subtype '' I₂)) ∧
          ∀ Gb ∈ frameReduction AK (MvPolynomial.map K₂.subtype '' I₂), Gb.totalDegree ≤ Δ.Fr.dg →
            ∃ G ∈ Δ.Fr.Ibar, MvPolynomial.rename (Fin.cast Δ.em) G = Gb

def ExistsBoundedDegreeSetWithWoundReduction : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η n t j hj} s e' Y => e' = 0 → j = s → j < n →
  DeckTransformProperties Y.S₀ hj → ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound →
    ∀ (B K₂ : Subfield Y.T.K') (θ : Y.T.K') (tK : Fin j → Y.T.K') (aK : Matrix (Fin F.M1) (Fin F.M) Y.T.K')
      (mmK : Matrix (Fin F.M) (Fin F.M) Y.T.K'),
      (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) → (∀ r l, (aK r l : P) = F.a r l) →
      (∀ a l, (mmK a l : P) = (F.A a a)⁻¹ * F.A a l) →
      (B : Set Y.T.K') = closure ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
        {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) : Set Y.T.K')) →
      IsClosed (K₂ : Set Y.T.K') → IsSeparable B θ → K₂ = B ⊔ Subfield.closure {θ} →
      (∀ x ∈ G.kap, ∃ y ∈ K₂, (y : P) = η x) → (∀ a, tK a ∈ K₂) →
      ForallIsometricEmbeddingPairs K₂ (fun _ _ i₁ i₂ => PairAgreesWithRelationCoeffs tK aK (fun a => ‖F.A a a‖⁻¹) mmK i₁ i₂) →
      (∃ tK2 : Fin j → K₂, (∀ a, ((tK2 a : Y.T.K') : P) = η (t (Fin.castLE hj a))) ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK2 ∧
        ∀ (c : (Fin j → Fin p) → K₂) (J : Fin j → Fin p),
          ‖monomial p (fun i => ((tK2 i : Y.T.K') : P)) J‖ * ‖((c J : Y.T.K') : P)‖ ^ p ≤
            ‖∑ I, monomial p (fun i => ((tK2 i : Y.T.K') : P)) I * ((c I : Y.T.K') : P) ^ p‖) →
      ∀ AK : Matrix (Fin F.M) (Fin F.M) Y.T.K', (∀ a l, (AK a l : P) = F.A a l) →
        ∃ I₂ : Set (MvPolynomial (Fin F.M) K₂), TotalDegreeBounded I₂ ∧ IsWound (frameReduction AK (MvPolynomial.map K₂.subtype '' I₂))

theorem existsBoundedDegreeSetWithWoundReduction_of_memOfInvariant (hCh : CharPBigField k p) (hTO : IsOrthoPBasisBaseGenerators k p) (hMemOfPairInvariant : MemOfInvariantUnderEmbeddingPairs.{u} p) (hExistsBoundedDegree : ExistsBoundedDegreeLiftOfReducedIdeal k p) :
    ExistsBoundedDegreeSetWithWoundReduction k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hjn hDk F Δ hO hW B K₂ θ tK aK mmK htK haK hmmK
    hB hcl hsep hK₂ hkap htKK hZC htK2 AK hAK
  have : CharP P p := hCh K P v G η n t s e' j hj hη hF hsj Y
  have : CompleteSpace Y.T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.sph
  have : CharP Y.T.K' p := WeightedFrameDistance.charP_of_ringHom p Y.T.K'.subtype
  obtain ⟨tK2, htK2e, htK2B, -⟩ := htK2
  have htKe : tK = fun i => (tK2 i : Y.T.K') := funext fun a => Subtype.ext ((htK a).trans (htK2e a).symm)
  obtain ⟨hTransferBound, hTOr⟩ := hTO K P v G η n t s e' j hj hη hF hsj Y he hjs tK htK
  rw [htKe] at hTransferBound hTOr
  have haK2 : ∀ r l, aK r l ∈ K₂ := fun r l =>
    hMemOfPairInvariant Y.T.K' K₂ j tK2 hcl htK2B hTransferBound hTOr (aK r l) (fun Ω _ _ ι₁ ι₂ hiso hag => (hZC Ω ι₁ ι₂ hiso hag).2 r l)
  obtain ⟨I₂, hI₂, hsub, htr⟩ := hExistsBoundedDegree K P v G η n t s e' j hj hη hF hsj Y he hjs hjn hDk F Δ hO hW B K₂ θ aK haK
    hB hcl hsep hK₂ hkap haK2 AK hAK
  refine ⟨I₂, hI₂, GroupAlgebraFrameReduction.isWound_of_span_totalDegree_le (MvPolynomial.rename (Fin.cast Δ.em) '' Δ.Fr.Ibar) _ Δ.Fr.dg
    (GroupAlgebraFrameReduction.isWound_image_rename_cast Δ.em _ hW) ?_ ?_ ?_⟩
  · rintro _ ⟨G, hG, rfl⟩; exact hsub G hG
  · rintro _ ⟨G, hG, rfl⟩
    exact (MvPolynomial.totalDegree_rename_le _ _).trans ((Δ.Ibar_eq G).1 hG).1
  · intro G hG hd
    obtain ⟨G0, hG0, rfl⟩ := htr G (GroupAlgebraFrameReduction.mem_frameReduction_of_mem_span _ _ G hG) hd
    exact Submodule.subset_span ⟨G0, hG0, rfl⟩

theorem existsTriangularApproxInClosureSup_of_existsGaussGenerators (hCh : CharPBigField k p) (hTO : IsOrthoPBasisBaseGenerators k p) (hResidueValueBasis : ExistsGaussGeneratorsOfSeparableExtension k p) (hTriangularIdealExists : ExistsBoundedDegreeSetWithWoundReduction k p)
    (hFI : UnitriangularApproxOfPairWeightedBounds.{u} p) (hFrameLimit : WeightedFrameLimitExists.{u}) (hGaussSectionExt : ExistsGaussSectionExtension.{u}) (hOrthogonalPBasisImmediate : OrthogonalPBasisOfSphericallyCompleteImmediate.{u} p)
    (hOrthonormalPBasis : NormalizedPBasisOrthonormalInSectionClosure.{u} p) (hImm : ImmediateSectionClosureCompositum.{u}) (hNW : DistLtOneOfAdditiveSystemCompositumClosureOfGauss.{u} p) (hD : WoundFrameDescentImmediate.{u} p) (hTriangularFrame : ExistsAmalgamationOrthoPBasis.{u} p)
    (hWoundTransfer : WoundnessTransfer.{u} p) (hFrameReductionDiagonalMulEq : FrameReductionDiagonalMulEq.{u}) : ExistsTriangularApproxInClosureSup k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hjn hDk F Δ hO hW π hπ B K₂ θ tK aK mmK htK haK hmmK
    hB hcl hsep hK₂ happ hkap htKK hZC htK2 hGauss
  have : CharP P p := hCh K P v G η n t s e' j hj hη hF hsj Y
  have : CompleteSpace Y.T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.sph
  have : CharP Y.T.K' p := WeightedFrameDistance.charP_of_ringHom p Y.T.K'.subtype
  obtain ⟨tK2, htK2e, htK2B, htK2O⟩ := htK2
  let ρ0 : Multiplicative ℝ →* Y.T.K' :=
    { toFun := fun a => ⟨((π a : Pˣ) : P), Y.T.le₁ (hπ a).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  let π' : Multiplicative ℝ →* Y.T.K'ˣ := ρ0.toHomUnits
  have hπ' : ∀ a, (((π' a : Y.T.K'ˣ) : Y.T.K') : P) = ((π a : Pˣ) : P) := fun a => rfl
  have hπ'n : ∀ a, ‖((π' a : Y.T.K'ˣ) : Y.T.K')‖ = Real.exp (Multiplicative.toAdd a) := fun a => (hπ a).2
  have hG : IsGaussSection K₂ π' := fun nn a γ hγ => by
    have h := hGauss nn (fun i => ⟨((a i : Y.T.K') : P), Subfield.mem_map.2 ⟨(a i : Y.T.K'), (a i).2, rfl⟩⟩) γ hγ
    show ‖((∑ i, ((a i : Y.T.K') * ((π' (Multiplicative.ofAdd (γ i)) : Y.T.K'ˣ) : Y.T.K')) : Y.T.K') : P)‖ =
      ⨆ i, ‖((a i : Y.T.K') : P)‖ * Real.exp (γ i)
    push_cast
    exact h
  have htKe : tK = fun i => (tK2 i : Y.T.K') := funext fun a => Subtype.ext ((htK a).trans (htK2e a).symm)
  obtain ⟨hTransferBound, hTOr⟩ := hTO K P v G η n t s e' j hj hη hF hsj Y he hjs tK htK
  rw [htKe] at hTransferBound hTOr
  let κ : K₂ →+* P := Y.T.K'.subtype.comp K₂.subtype
  have htO : ∀ (c : (Fin j → Fin p) → K₂) (J : Fin j → Fin p),
      ‖monomial p tK2 J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p tK2 I * c I ^ p‖ := by
    intro c J
    have h := htK2O c J
    calc ‖monomial p tK2 J‖ * ‖c J‖ ^ p = ‖κ (monomial p tK2 J)‖ * ‖κ (c J)‖ ^ p := rfl
      _ = ‖monomial p (fun i => κ (tK2 i)) J‖ * ‖κ (c J)‖ ^ p := by rw [WeightedFrameDistance.map_monomial]
      _ ≤ ‖∑ I, monomial p (fun i => κ (tK2 i)) I * κ (c I) ^ p‖ := h
      _ = ‖κ (∑ I, monomial p tK2 I * c I ^ p)‖ := by
        rw [map_sum]
        refine congrArg norm (Finset.sum_congr rfl fun I _ => ?_)
        rw [map_mul, map_pow, WeightedFrameDistance.map_monomial]
      _ = ‖∑ I, monomial p tK2 I * c I ^ p‖ := rfl
  let A : Matrix (Fin F.M) (Fin F.M) Y.T.K' := Matrix.of fun a l => ⟨F.A a l, F.A_mem a l⟩
  have hAd : ∀ a, A a a ≠ 0 := fun a h => (F.diag a).2 (congrArg Subtype.val h)
  have hAt : ∀ a l, a < l → A a l = 0 := fun a l h => Subtype.ext (F.tri a l h)
  have hmmE : mmK = Matrix.of fun a l => (A a a)⁻¹ * A a l := by
    ext a l
    rw [hmmK]
    simp [A]
  have hZC' : ForallIsometricEmbeddingPairs K₂ (fun _ _ ι₁ ι₂ => PairAgreesWithWeightedTransition (fun _ : Fin 0 => (0 : Y.T.K')) (fun a => ‖A a a‖⁻¹)
      (Matrix.of fun a l => (A a a)⁻¹ * A a l) ι₁ ι₂) := by
    intro Ω _ _ ι₁ ι₂ hiso hag
    have h := (hZC Ω ι₁ ι₂ hiso hag).1
    rw [hmmE] at h
    exact ⟨fun a => a.elim0, h.2.1, h.2.2⟩
  obtain ⟨F', r, x'', hF'K, hx'', hF'1, hmax, hinj, hdens⟩ := hResidueValueBasis K P v G η n t s e' j hj hη hF hsj Y he hjs hjn B K₂ θ
    hB hcl hsep hK₂ hkap ⟨tK2, htK2e, htK2B, htK2O⟩
  obtain ⟨I₂, hI₂, hWd⟩ := hTriangularIdealExists K P v G η n t s e' j hj hη hF hsj Y he hjs hjn hDk F Δ hO hW B K₂ θ tK aK mmK htK haK
    hmmK hB hcl hsep hK₂ hkap htKK hZC ⟨tK2, htK2e, htK2B, htK2O⟩ A (fun _ _ => rfl)
  obtain ⟨A'', hmem, htri, hdiag, hwith⟩ := WeightedFrameDistance.exists_lowerTriangular_isFrameDistLE_diagonal_mul p hFI hFrameLimit hGaussSectionExt hOrthogonalPBasisImmediate hOrthonormalPBasis hImm hNW hD hTriangularFrame hWoundTransfer hFrameReductionDiagonalMulEq
    LinearSubstitutionUnitNorm.isWoundLinearSubstDiagonalIff gaussExtensionIsometricEmbedding K₂ hcl π' hπ'n hG tK2 htK2B htO hTransferBound hTOr A hAd hAt hZC' F' r x'' hF'K hx'' hF'1 hmax
    hinj hdens I₂ hI₂ hWd
  refine ⟨A''.map Y.T.K'.subtype, fun a l => ?_, fun a l h => ?_, fun a => ?_, ?_⟩
  · have h1 := image_closure_subset_closure_image continuous_subtype_val ⟨A'' a l, hmem a l, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨x, hx, rfl⟩
    have hx' : Y.T.K'.subtype x ∈ (K₂ ⊔ Subfield.closure (Set.range fun a => ((π' a : Y.T.K'ˣ) : Y.T.K'))).map
        Y.T.K'.subtype := ⟨x, hx, rfl⟩
    rw [Subfield.map_sup, RingHom.map_field_closure, ← Set.range_comp] at hx'
    exact hx'
  · rw [Matrix.map_apply, htri a l h, map_zero]
  · rw [Matrix.map_apply, hdiag a]
    rfl
  · have e : (Matrix.diagonal (fun a => ((π' (Multiplicative.ofAdd (Real.log ‖A a a‖)) : Y.T.K'ˣ) : Y.T.K') *
        (A a a)⁻¹) * A).map Y.T.K'.subtype =
        Matrix.diagonal (fun a => ((π (Multiplicative.ofAdd (Real.log ‖F.A a a‖)) : Pˣ) : P) * (F.A a a)⁻¹) * F.A := by
      rw [Matrix.map_mul, Matrix.diagonal_map (map_zero _)]
      rfl
    rw [← e]
    exact WeightedFrameDistance.isFrameDistLE_iff_weightedClose_one.2 ((WeightedFrameDistance.weightedClose_map_iff Y.T.K'.subtype (fun _ => rfl) _).2 (WeightedFrameDistance.isFrameDistLE_iff_weightedClose_one.1 hwith))

theorem existsTriangularApproxInClosureSup_of_residueValueBasis [CharP k p] (hCh : CharPBigField k p) (hTO : IsOrthoPBasisBaseGenerators k p) (hResidueValueBasis : ExistsResidueValueBasisOfOrthogonalMonomials.{u} p) (hXL : ExistsGaussLayoutIndependentValues k p)
    (hMemOfPairInvariant : MemOfInvariantUnderEmbeddingPairs.{u} p) (hExistsBoundedDegree : ExistsBoundedDegreeLiftOfReducedIdeal k p)
    (hFI : UnitriangularApproxOfPairWeightedBounds.{u} p) (hFrameLimit : WeightedFrameLimitExists.{u}) (hGaussSectionExt : ExistsGaussSectionExtension.{u}) (hOrthogonalPBasisImmediate : OrthogonalPBasisOfSphericallyCompleteImmediate.{u} p)
    (hOrthonormalPBasis : NormalizedPBasisOrthonormalInSectionClosure.{u} p) (hImm : ImmediateSectionClosureCompositum.{u}) (hNW : DistLtOneOfAdditiveSystemCompositumClosureOfGauss.{u} p) (hD : WoundFrameDescentImmediate.{u} p) (hTriangularFrame : ExistsAmalgamationOrthoPBasis.{u} p)
    (hWoundTransfer : WoundnessTransfer.{u} p) (hFrameReductionDiagonalMulEq : FrameReductionDiagonalMulEq.{u}) : ExistsTriangularApproxInClosureSup k p :=
  existsTriangularApproxInClosureSup_of_existsGaussGenerators k p hCh hTO (existsGaussGeneratorsOfSeparableExtension_of_residueValueBasis k p hResidueValueBasis hXL) (existsBoundedDegreeSetWithWoundReduction_of_memOfInvariant k p hCh hTO hMemOfPairInvariant hExistsBoundedDegree) hFI hFrameLimit hGaussSectionExt hOrthogonalPBasisImmediate hOrthonormalPBasis
    hImm hNW hD hTriangularFrame hWoundTransfer hFrameReductionDiagonalMulEq

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
