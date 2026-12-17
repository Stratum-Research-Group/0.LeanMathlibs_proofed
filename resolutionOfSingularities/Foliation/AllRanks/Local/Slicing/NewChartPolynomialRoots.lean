import Desingularization.MathlibCompat.RingHom
import Foliation.AllRanks.Local.Slicing.NewChartQuotients

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

theorem roots_nodup_card_of_irreducible_algebraicIndependent {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L] [IsAlgClosed L] {je : ℕ}
    {e : Fin je → L} (he : AlgebraicIndependent k e) {Pl : Polynomial (Algebra.adjoin k (Set.range e))}
    (hirr : Irreducible Pl) {a : L} (ha : aeval a Pl = 0) :
    (Pl.map (algebraMap (Algebra.adjoin k (Set.range e)) L)).roots.Nodup ∧
      (Pl.map (algebraMap (Algebra.adjoin k (Set.range e)) L)).roots.card = Pl.natDegree := by
  have hinjS : Function.Injective (algebraMap (Algebra.adjoin k (Set.range e)) L) := Subtype.val_injective
  refine ⟨?_, by rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective hinjS]⟩
  have hdeg : Pl.natDegree ≠ 0 := by
    intro h0
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC, aeval_C] at ha
    have : Pl.coeff 0 = 0 := hinjS (by rw [ha, _root_.map_zero])
    apply hirr.ne_zero
    rw [hC, this, _root_.map_zero]
  let er : MvPolynomial (Fin je) k ≃+* Algebra.adjoin k (Set.range e) := he.aevalEquiv.toRingEquiv
  let P' : Polynomial (MvPolynomial (Fin je) k) := Pl.map er.symm.toRingHom
  have hP'e : P'.map er.toRingHom = Pl := by
    rw [Polynomial.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, Polynomial.map_id]
  have hirr' : Irreducible P' :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv er.symm).toMulEquiv).2 hirr
  have hdeg' : P'.natDegree ≠ 0 := by
    rwa [natDegree_map_eq_of_injective er.symm.injective]
  have hprim : P'.IsPrimitive := hirr'.isPrimitive hdeg'
  letI : GCDMonoid (MvPolynomial (Fin je) k) := UniqueFactorizationMonoid.toGCDMonoid _
  have hirrF : Irreducible (P'.map (algebraMap (MvPolynomial (Fin je) k) (FractionRing (MvPolynomial (Fin je) k)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hirr'
  haveI : CharZero (FractionRing (MvPolynomial (Fin je) k)) := by
    have hinj : Function.Injective ((algebraMap (MvPolynomial (Fin je) k) (FractionRing (MvPolynomial (Fin je) k))).comp
      (algebraMap k (MvPolynomial (Fin je) k))) :=
      (IsFractionRing.injective (MvPolynomial (Fin je) k) (FractionRing (MvPolynomial (Fin je) k))).comp
        (algebraMap k (MvPolynomial (Fin je) k)).injective
    exact charZero_of_injective_ringHom hinj
  have hsep := hirrF.separable
  have hinj' : Function.Injective ((algebraMap (Algebra.adjoin k (Set.range e)) L).comp er.toRingHom) :=
    hinjS.comp er.injective
  have hmap : (P'.map (algebraMap _ (FractionRing (MvPolynomial (Fin je) k)))).map (IsFractionRing.lift hinj') =
      Pl.map (algebraMap (Algebra.adjoin k (Set.range e)) L) := by
    have hcomp : (IsFractionRing.lift hinj').comp (algebraMap _ (FractionRing (MvPolynomial (Fin je) k))) =
        (algebraMap (Algebra.adjoin k (Set.range e)) L).comp er.toRingHom := by
      refine RingHom.ext fun c => ?_
      rw [RingHom.comp_apply, IsFractionRing.lift_algebraMap]
    rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, hP'e]
  have h2 := hsep.map (f := IsFractionRing.lift hinj')
  rw [hmap] at h2
  exact nodup_roots h2

theorem algHom_adjoin_ext_of_eqOn {k A B : Type*} [CommSemiring k] [CommSemiring A] [Semiring B] [Algebra k A] [Algebra k B]
    {s : Set A} (f g : Algebra.adjoin k s →ₐ[k] B)
    (h : ∀ x (hx : x ∈ s), f ⟨x, Algebra.subset_adjoin hx⟩ = g ⟨x, Algebra.subset_adjoin hx⟩) : f = g := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    have e : (⟨algebraMap k A r, Subalgebra.algebraMap_mem _ r⟩ : Algebra.adjoin k s) = algebraMap k _ r := rfl
    rw [e, AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, add_mem hx hy⟩ : Algebra.adjoin k s) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, _root_.map_add, _root_.map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, mul_mem hx hy⟩ : Algebra.adjoin k s) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, _root_.map_mul, _root_.map_mul, ihx, ihy]

section ALG

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} {Q : SliceLiftChoices P}
variable {m : ℕ} {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {R'E : Subalgebra k E}
  {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E} {tE : Fin Q.sliceChart.d → R'E}

namespace IsSlicedChartEmbedding

variable (h : IsSlicedChartEmbedding Q m xt xtt newF R'E ι yv tE)
include h

theorem embedding_prod_boundaryVar_pow (s : ℕ) : ∃ U : SliceCompletionWithVariable Q.sliceChart, IsUnit U ∧
    ι (∏ i, yv (.inl i) ^ s) = Q.boundaryProduct ^ s * U := by
  choose t ht he using fun i => (h.isXtt i).2
  have hx : ∀ i, ι (yv (.inl i)) = Q.sliceBoundaryInCompletion i * (1 + t i) := fun i =>
    IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ((h.image_vars _).trans ((h.newParams_inl i).trans (he i)))
  refine ⟨∏ i, (1 + t i) ^ s, ?_, ?_⟩
  · rw [show (∏ i, (1 + t i) ^ s) = ((∏ i, (isUnit_one_add_of_isBoundarySmall Q h.isCompletionMap_slice h.isCompletionInclusion_slice h.one_le_smallness (ht i) i).unit ^ s :
      (SliceCompletionWithVariable Q.sliceChart)ˣ) : SliceCompletionWithVariable Q.sliceChart) by simp]
    exact Units.isUnit _
  · rw [_root_.map_prod]
    simp only [_root_.map_pow, hx, mul_pow, Finset.prod_mul_distrib]
    unfold SliceLiftChoices.boundaryProduct
    rw [Finset.prod_pow]

theorem exists_img_of_root {S : Type*} [CommRing S] (σE : S →+* E) (σF : S →+* Q.ExtendedFractionField)
    (hσ : ∀ c, IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (σE c) (σF c)) (Pl : Polynomial S) (hne : Pl.map σF ≠ 0) {x : Q.ExtendedFractionField}
    (hroot : (Pl.map σF).IsRoot x) (hx : Q.IsInCompletionLocalized x) : ∃ β : E, IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι β x := by
  obtain ⟨s, r, hr⟩ := hx
  obtain ⟨U, hU, hιd⟩ := h.embedding_prod_boundaryVar_pow s
  set d : R'E := ∏ i, yv (.inl i) ^ s with hd
  have hd0 : (d : E) ≠ 0 := by
    rw [hd]; push_cast
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h.boundaryVar_ne_zero i)
  set r' := U * r with hr'
  have hr'e : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField r' = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι d) * x := by
    rw [hr', hιd, _root_.map_mul, _root_.map_mul, ← hr, _root_.map_pow]; ring

  set n := (Pl.map σF).natDegree
  have hf : ∀ i, ∃ f : FractionRing R'E, fractionRingToAmbient (R'E := R'E) f = σE (Pl.coeff i) ∧ fractionRingToExtendedFraction (Fb := Q.ExtendedFractionField) ι h.injective f = σF (Pl.coeff i) :=
    fun i => (isFractionImageUnder_iff ι h.injective _ _).1 (hσ _)
  choose f hfE hfF using hf
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R'E) (Finset.range (n + 1)) f
  choose g hg using fun i (hi : i ∈ Finset.range (n + 1)) => hb i hi
  have hgF : ∀ i (hi : i ∈ Finset.range (n + 1)),
      algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι (g i hi)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι b) * σF (Pl.coeff i) := by
    intro i hi
    have h1 := congrArg (fractionRingToExtendedFraction (Fb := Q.ExtendedFractionField) ι h.injective) (hg i hi)
    have e1 : ∀ z : R'E, fractionRingToExtendedFraction (Fb := Q.ExtendedFractionField) ι h.injective (algebraMap R'E (FractionRing R'E) z) =
        algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι z) := fun z => IsFractionRing.lift_algebraMap _ z
    rw [Algebra.smul_def, _root_.map_mul, e1, e1, hfF] at h1
    exact h1

  let S' := Algebra.adjoin k (Set.range ι)
  let a : ℕ → S' := fun i => if hi : i ∈ Finset.range (n + 1) then
    ⟨ι (g i hi * d ^ (n - i)), Algebra.subset_adjoin ⟨_, rfl⟩⟩ else 0
  let G : Polynomial S' := ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (a i)
  have hb0 : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι (b : R'E)) ≠ 0 := by
    intro h0
    have := nonZeroDivisors.coe_ne_zero b
    exact this (h.injective ((IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) (h0.trans (_root_.map_zero _).symm) |>.trans
      (_root_.map_zero ι).symm))
  have hGne : G ≠ 0 := by
    intro h0
    have hc := congrArg (fun q => q.coeff n) h0
    simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single n (fun j _ hj => if_neg hj) (fun hn => absurd (Finset.self_mem_range_succ n) hn),
      if_pos rfl] at hc
    have hmem : n ∈ Finset.range (n + 1) := Finset.self_mem_range_succ n
    simp only [a, dif_pos hmem, Nat.sub_self, pow_zero, mul_one] at hc
    have hc' : ι (g n hmem) = 0 := congrArg Subtype.val hc
    have := hgF n hmem
    rw [hc', _root_.map_zero] at this
    have hlc : σF (Pl.coeff n) ≠ 0 := by
      rw [← Polynomial.coeff_map]; exact Polynomial.leadingCoeff_ne_zero.2 hne
    exact mul_ne_zero hb0 hlc this.symm
  have hGr : Polynomial.aeval r' G = 0 := by
    apply IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
    rw [RingHom.map_zero]
    rw [show Polynomial.aeval r' G = ∑ i ∈ Finset.range (n + 1),
      Polynomial.aeval r' (Polynomial.monomial i (a i)) from map_sum (Polynomial.aeval r') _ _]
    simp only [RingHom.map_finsetSum, Polynomial.aeval_monomial]
    rw [Finset.sum_congr rfl (g := fun i => algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι b) *
        algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι d) ^ n * (σF (Pl.coeff i) * x ^ i))]
    · rw [← Finset.mul_sum]
      have : ∑ i ∈ Finset.range (n + 1), σF (Pl.coeff i) * x ^ i = (Pl.map σF).eval x := by
        rw [Polynomial.eval_eq_sum_range]
        simp only [Polynomial.coeff_map]
        rfl
      rw [this, hroot.eq_zero, mul_zero]
    · intro i hi
      simp only [a, dif_pos hi]
      rw [_root_.map_mul, _root_.map_pow, hr'e]
      show algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι (g i hi * d ^ (n - i))) * _ = _
      rw [_root_.map_mul, _root_.map_mul, _root_.map_pow, _root_.map_pow, hgF i hi, mul_pow]
      have hle : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι d) ^ n = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι d) ^ (n - i) *
          algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι d) ^ i := by rw [← pow_add, Nat.sub_add_cancel hle]
      rw [this]; ring
  have hS' : IsAlgebraic S' r' := ⟨G, hGne, hGr⟩
  have hT : IsAlgebraic (Algebra.adjoin k (Set.range (fun j => ι (tE j)) ∪ Set.range (fun v => ι (yv v)))) r' := by
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic (fun y hy => ?_) hS'
    obtain ⟨z, rfl⟩ := hy.1
    exact (h.mem_range_iff_isAlgebraic _).1 ⟨z, rfl⟩
  obtain ⟨z, hz⟩ := (h.mem_range_iff_isAlgebraic r').2 hT
  exact ⟨(z : E) / d, z, d, hd0, rfl, by rw [hz, hr'e]⟩

end IsSlicedChartEmbedding

end ALG

section B0

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} {Q : SliceLiftChoices P}
variable {m : ℕ} {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {R'E : Subalgebra k E}
  {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E} {tE : Fin Q.sliceChart.d → R'E}

namespace IsSlicedChartEmbedding

variable (h : IsSlicedChartEmbedding Q m xt xtt newF R'E ι yv tE)
include h

theorem hasTriangularPresentation_degreeZero [CharZero k] (hEH : IsAlgClosed Q.sliceAmbient) (p : Fin Q.sliceChart.c)
    (he0 : AlgebraicIndependent k (Q.sliceChart.centerParam p)) (hP0 : Irreducible (Q.sliceChart.centerPoly p))
    (hroot0 : Polynomial.aeval (Q.sliceChart.center p) (Q.sliceChart.centerPoly p) = 0)
    {je : ℕ} (eT : Fin je → E) (hje : je = Q.sliceChart.numCenterParams p)
    (φ : Algebra.adjoin k (Set.range (Q.sliceChart.centerParam p)) ≃ₐ[k] Algebra.adjoin k (Set.range eT))
    (θF : Algebra.adjoin k (Set.range eT) →ₐ[k] Q.ExtendedFractionField)
    (hθ : ∀ c : Algebra.adjoin k (Set.range eT), IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (c : E) (θF c))
    (rh : Fin Q.sliceChart.r → ℤ) (atf : Q.sliceAmbient → Q.ExtendedFractionField)
    (hat : ∀ a' ∈ centrePolynomialRoots Q.sliceChart p, (((Q.sliceChart.centerPoly p).map φ.toAlgHom.toRingHom).map θF.toRingHom).IsRoot (atf a') ∧
      Q.IsInCompletionLocalized (atf a'))
    (hlc : Q.IsUnitLaurent (((Q.sliceChart.centerPoly p).map φ.toAlgHom.toRingHom).map θF.toRingHom).leadingCoeff)
    (hdiff : ∀ a' ∈ centrePolynomialRoots Q.sliceChart p, ∀ a'' ∈ centrePolynomialRoots Q.sliceChart p, a' ≠ a'' → Q.IsUnitLaurent (atf a' - atf a'') ∧
      (Q.IsInCompletion ((atf a' - atf a'') / ∏ i, xtt i ^ rh i) ∨ Q.IsInCompletion ((∏ i, xtt i ^ rh i) / (atf a' - atf a'')))) :
    let PE := ((Q.sliceChart.centerPoly p).map φ.toAlgHom.toRingHom).map (algebraMap (Algebra.adjoin k (Set.range eT)) E)
    (∀ z ∈ PE.roots, ∃ N : ℕ, (∏ i, (yv (.inl i) : E)) ^ N * z ∈ R'E) ∧
    (∃ w : R'E, IsUnit w ∧ ∃ b : Fin Q.sliceChart.r → ℤ, PE.leadingCoeff = (w : E) * ∏ i, (yv (.inl i) : E) ^ b i) ∧
    ∀ z' ∈ PE.roots, ∀ z'' ∈ PE.roots, z' ≠ z'' →
      (∃ w : R'E, IsUnit w ∧ ∃ b : Fin Q.sliceChart.r → ℤ, z' - z'' = (w : E) * ∏ i, (yv (.inl i) : E) ^ b i) ∧
      ((z' - z'') / ∏ i, (yv (.inl i) : E) ^ rh i ∈ R'E ∨ (∏ i, (yv (.inl i) : E) ^ rh i) / (z' - z'') ∈ R'E) := by
  intro PE
  set PT := (Q.sliceChart.centerPoly p).map φ.toAlgHom.toRingHom with hPT
  set PF := PT.map θF.toRingHom with hPF
  have hσ : ∀ c, IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι ((algebraMap (Algebra.adjoin k (Set.range eT)) E) c) (θF.toRingHom c) :=
    fun c => hθ c

  have hθinj : Function.Injective θF := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h1 := hθ c
    rw [hc] at h1
    exact Subtype.ext ((isFractionImageUnder_eq_zero_iff h.injective h1).2 rfl)
  have hφinj : Function.Injective φ.toAlgHom.toRingHom := φ.injective

  obtain ⟨hnd, hcard⟩ := roots_nodup_card_of_irreducible_algebraicIndependent he0 hP0 hroot0
  have hR0 : centrePolynomialRoots Q.sliceChart p = ((Q.sliceChart.centerPoly p).map (algebraMap _ Q.sliceAmbient)).roots := rfl

  have hβ : ∀ a' ∈ centrePolynomialRoots Q.sliceChart p, ∃ β : E, IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι β (atf a') := by
    intro a' ha'
    have hPFne : PF ≠ 0 := by
      rw [hPF, hPT, Polynomial.map_map]
      exact (Polynomial.map_ne_zero_iff (fun x y hxy => hφinj (hθinj hxy))).2 hP0.ne_zero
    exact h.exists_img_of_root _ _ hσ PT (by rw [← hPF]; exact hPFne) (hat a' ha').1 (hat a' ha').2
  choose! β hβi using hβ
  have hβroot : ∀ a' ∈ centrePolynomialRoots Q.sliceChart p, β a' ∈ PE.roots := by
    intro a' ha'
    have hne : PE ≠ 0 := by
      simp only [PE, Polynomial.map_map]
      exact (Polynomial.map_ne_zero_iff (Subtype.val_injective.comp hφinj)).2 hP0.ne_zero
    rw [Polynomial.mem_roots hne]
    exact (isFractionImageUnder_isRoot_iff h.injective _ _ hσ PT (hβi a' ha')).2 (hat a' ha').1
  have hβinj : ∀ a' ∈ centrePolynomialRoots Q.sliceChart p, ∀ a'' ∈ centrePolynomialRoots Q.sliceChart p, β a' = β a'' → a' = a'' := by
    intro a' ha' a'' ha'' he
    by_contra hne
    obtain ⟨⟨W, hW, b, hWb⟩, -⟩ := hdiff a' ha' a'' ha'' hne
    have h1 : atf a' = atf a'' := isFractionImageUnder_unique h.injective (hβi a' ha') (he ▸ hβi a'' ha'')
    rw [h1, sub_self] at hWb
    have : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField W * Q.completionLaurentMonomial b ≠ 0 := by
      refine mul_ne_zero (fun h0 => hW.ne_zero (IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (h0.trans (_root_.map_zero _).symm)))
        (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ fun h0 =>
          sliceBoundaryInCompletion_ne_zero Q h.isCompletionMap_slice h.isCompletionInclusion_slice i (IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (h0.trans (_root_.map_zero _).symm)))
    exact this hWb.symm

  have hall : ∀ z ∈ PE.roots, ∃ a' ∈ centrePolynomialRoots Q.sliceChart p, z = β a' := by
    classical
    have hsub : (centrePolynomialRoots Q.sliceChart p).toFinset.image β ⊆ PE.roots.toFinset := by
      intro z hz
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hz
      exact Multiset.mem_toFinset.2 (hβroot a' (Multiset.mem_toFinset.1 ha'))
    have hcard1 : ((centrePolynomialRoots Q.sliceChart p).toFinset.image β).card = (Q.sliceChart.centerPoly p).natDegree := by
      rw [Finset.card_image_of_injOn (fun a' ha' a'' ha'' he => hβinj a' (Multiset.mem_toFinset.1 ha') a''
        (Multiset.mem_toFinset.1 ha'') he), Multiset.toFinset_card_of_nodup (hR0 ▸ hnd), hR0, hcard]
    have hcard2 : PE.roots.toFinset.card ≤ (Q.sliceChart.centerPoly p).natDegree := by
      refine le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) ?_)
      simp only [PE, Polynomial.map_map]
      rw [Polynomial.natDegree_map_eq_of_injective (Subtype.val_injective.comp hφinj)]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard1]; exact hcard2)
    intro z hz
    have : z ∈ (centrePolynomialRoots Q.sliceChart p).toFinset.image β := heq ▸ Multiset.mem_toFinset.2 hz
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 this
    exact ⟨a', Multiset.mem_toFinset.1 ha', rfl⟩
  refine ⟨fun z hz => ?_, ?_, fun z' hz' z'' hz'' hne => ?_⟩
  · obtain ⟨a', ha', rfl⟩ := hall z hz
    obtain ⟨s, r, hr⟩ := (hat a' ha').2
    obtain ⟨U, hU, hιd⟩ := h.embedding_prod_boundaryVar_pow s
    have h1 := isFractionImageUnder_mul h.injective (isFractionImageUnder_coe (Fb := Q.ExtendedFractionField) (ι := ι) (∏ i, yv (.inl i) ^ s)) (hβi a' ha')
    rw [hιd] at h1
    have e : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.boundaryProduct ^ s * U) * atf a' = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (U * r) := by
      rw [_root_.map_mul, _root_.map_mul, _root_.map_pow, ← hr]; ring
    rw [e] at h1
    obtain ⟨z0, hz0, -⟩ := exists_mem_of_isFractionImageUnder_algebraMap h.injective h.mem_range_iff_isAlgebraic h1
    refine ⟨s, ?_⟩
    rw [← Finset.prod_pow]
    have : ((∏ i, yv (.inl i) ^ s : R'E) : E) = ∏ i, (yv (.inl i) : E) ^ s := by push_cast; rfl
    rw [← this, ← hz0]; exact z0.2
  · obtain ⟨W, hW, b, hWb⟩ := hlc
    have h1 : IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (PE.leadingCoeff) (PF.leadingCoeff) := by
      simp only [PE, PF]
      rw [Polynomial.leadingCoeff_map_of_injective Subtype.val_injective,
        Polynomial.leadingCoeff_map_of_injective hθinj]
      exact hθ _
    rw [hWb] at h1
    obtain ⟨w, hw, he⟩ := h.isUnitMulLaurentMonomial_of_completion hW b h1
    exact ⟨w, hw, b, he⟩
  · obtain ⟨a', ha', rfl⟩ := hall z' hz'
    obtain ⟨a'', ha'', rfl⟩ := hall z'' hz''
    have hne' : a' ≠ a'' := fun he => hne (he ▸ rfl)
    obtain ⟨⟨W, hW, b, hWb⟩, hq⟩ := hdiff a' ha' a'' ha'' hne'
    have h1 := isFractionImageUnder_sub h.injective (hβi a' ha') (hβi a'' ha'')
    refine ⟨?_, ?_⟩
    · rw [hWb] at h1
      obtain ⟨w, hw, he⟩ := h.isUnitMulLaurentMonomial_of_completion hW b h1
      exact ⟨w, hw, b, he⟩
    · rcases hq with ⟨r, hr⟩ | ⟨r, hr⟩
      · have h2 := isFractionImageUnder_div h.injective h1 (h.img_prod_boundaryVar_zpow rh)
        rw [hr] at h2
        obtain ⟨z0, hz0, -⟩ := exists_mem_of_isFractionImageUnder_algebraMap h.injective h.mem_range_iff_isAlgebraic h2
        exact Or.inl (hz0 ▸ z0.2)
      · have h2 := isFractionImageUnder_div h.injective (h.img_prod_boundaryVar_zpow rh) h1
        rw [hr] at h2
        obtain ⟨z0, hz0, -⟩ := exists_mem_of_isFractionImageUnder_algebraMap h.injective h.mem_range_iff_isAlgebraic h2
        exact Or.inr (hz0 ▸ z0.2)

end IsSlicedChartEmbedding

end B0

end

end Foliation.AllRanks.Local.Slicing
