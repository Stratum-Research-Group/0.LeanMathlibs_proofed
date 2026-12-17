import Desingularization.FunctorialResolution.ValuativeIdealBounds.NormsOfPowers
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm

lemma generator_mem_of_span_eq_mul {A : Type u} [CommRing A] {𝔠 IS : Ideal A} {mc : ℕ} {cc : Fin mc → A}
    (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS)) (i : Fin mc) : cc i ∈ IS := by
  have h : cc i ∈ 𝔠 * (𝔠 * IS) := by
    rw [← hspan]
    exact Ideal.subset_span ⟨i, rfl⟩
  have h1 : 𝔠 * (𝔠 * IS) ≤ 𝔠 * IS := Ideal.mul_le_right
  have h2 : 𝔠 * IS ≤ IS := Ideal.mul_le_right
  exact h2 (h1 h)

private lemma mem_nonZeroDivisors_of_forall_minimalPrimes {R : Type*} [CommRing R] [IsReduced R] {x : R}
    (hx : ∀ p ∈ minimalPrimes R, x ∉ p) : x ∈ nonZeroDivisors R := by
  refine mem_nonZeroDivisors_of_forall_mul (fun y hy => ?_)
  have hrad : y ∈ (⊥ : Ideal R).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine Submodule.mem_sInf.mpr (fun p hp => ?_)
    have hpr : Ideal.IsPrime p := hp.1.1
    have h0 : y * x ∈ p := hy ▸ p.zero_mem
    exact (hpr.mem_or_mem h0).resolve_right (hx p hp)
  obtain ⟨n, hn⟩ := hrad
  exact IsNilpotent.eq_zero ⟨n, by simpa using hn⟩

private lemma exists_add_mul_not_mem_minimalPrimes {R : Type*} [CommRing R] [IsNoetherianRing R] {t : R}
    (ht : ∀ p ∈ minimalPrimes R, t ∉ p) (g : R) : ∃ c : R, ∀ p ∈ minimalPrimes R, g + t * c ∉ p := by
  classical
  let M : Finset (Ideal R) := (minimalPrimes.finite_of_isNoetherianRing R).toFinset
  let B : Finset (Ideal R) := M.filter (fun p => g ∈ p)
  let N : Finset (Ideal R) := M.filter (fun p => g ∉ p)
  have hprime : ∀ p ∈ M, p.IsPrime := fun p hp => ((Set.Finite.mem_toFinset _).mp hp).1.1
  have key : ¬ ((N.inf id : Ideal R) : Set R) ⊆ ⋃ q ∈ (↑B : Set (Ideal R)), ((id q : Ideal R) : Set R) := by
    intro h
    rw [Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun q hq _ _ => hprime q (Finset.mem_filter.mp hq).1)] at h
    obtain ⟨q, hqB, hq⟩ := h
    obtain ⟨hqM, hgq⟩ := Finset.mem_filter.mp hqB
    haveI := hprime q hqM
    obtain ⟨p, hpN, hpq⟩ := (Ideal.IsPrime.inf_le' (s := N) (f := id) this).mp hq
    obtain ⟨hpM, hgp⟩ := Finset.mem_filter.mp hpN
    have hqmin := (Set.Finite.mem_toFinset _).mp hqM
    have hpmin := (Set.Finite.mem_toFinset _).mp hpM
    exact hgp (hqmin.2 hpmin.1 hpq hgq)
  obtain ⟨c, hcN, hcB⟩ := Set.not_subset.mp key
  refine ⟨c, fun p hp hmem => ?_⟩
  have hpM : p ∈ M := (Set.Finite.mem_toFinset _).mpr hp
  haveI hpr : p.IsPrime := hprime p hpM
  by_cases hg : g ∈ p
  · have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hpM, hg⟩
    have htc : t * c ∈ p := by simpa using p.sub_mem hmem hg
    rcases hpr.mem_or_mem htc with h | h
    · exact ht p hp h
    · exact hcB (Set.mem_biUnion (x := p) hpB h)
  · have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hpM, hg⟩
    have hc : c ∈ p := (Finset.inf_le (f := id) hpN) hcN
    exact hg (by simpa using p.sub_mem hmem (p.mul_mem_left t hc))

lemma exists_nonZeroDivisor_generators_valuativeIdeal (hFG : IntegralClosureFiniteType.{u}) {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K] (k : Type u) [Field k] [PerfectField k] [Algebra k A]
    (hft : Algebra.FiniteType k A) (hred : IsReduced A) {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    {S : JetSetup k A K Q q m} {T6 : S.TubeCover} {hρ : IsRepresentation S.ρ} {F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)}
    {ι Λ : Type} [Fintype ι] [Fintype Λ] {Ach : ι → Subalgebra k S.AmbientFunctionField} {ci cj : Λ → ι}
    {hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField} {J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField} {k₀ d : ℕ}
    (hP : JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d) {𝔠 IS : Ideal A} (hIS : Q.baseIdeal = IS) {mc : ℕ} (cc : Fin mc → A)
    (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS)) (hnzd : ∀ i, cc i ∈ nonZeroDivisors A) {mn : Fin mc → ℕ}
    (nnG : ∀ i, Fin (mn i) → K) (i : Fin mc) (l : Fin (mn i)) :
    ∃ (n : ℕ) (g : Fin n → secondChart (K := K) cc nnG i l),
      Ideal.span (Set.range g) = boundedValuationIdeal S Ach J d (secondChart (K := K) cc nnG i l) ∧ ∀ j, g j ∈ nonZeroDivisors _ := by
  classical
  set X := secondChart (K := K) cc nnG i l with hX
  haveI : IsNoetherianRing X := isNoetherianRing_of_fg k hft X (refinedChart_fg hFG k hft hred cc nnG i l)
  haveI : IsReduced X := isReduced_subalgebra hred X
  have hcc : cc i ∈ Q.baseIdeal := hIS ▸ generator_mem_of_span_eq_mul hspan i
  let t : X := ⟨algebraMap A K (cc i ^ (k₀ * d)), X.algebraMap_mem _⟩
  have htI : t ∈ boundedValuationIdeal S Ach J d X :=
    algebraMap_mem_valuativeIdeal_of_mem_pow hP X (Ideal.pow_mem_pow hcc _)
  have htn : t ∈ nonZeroDivisors X := algebraMap_mem_nonZeroDivisors_subalgebra X (pow_mem (hnzd i) _)
  have htp : ∀ p ∈ minimalPrimes X, t ∉ p := fun p hp htp =>
    Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) htp htn
  obtain ⟨n, g₀, hg₀⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (boundedValuationIdeal S Ach J d X))
  choose c hc using fun j => exists_add_mul_not_mem_minimalPrimes htp (g₀ j)
  have hg₀mem : ∀ j, g₀ j ∈ boundedValuationIdeal S Ach J d X := fun j => hg₀ ▸ Submodule.subset_span ⟨j, rfl⟩
  refine ⟨n + 1, Fin.cons t (fun j => g₀ j + t * c j), le_antisymm ?_ ?_, ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using htI
    · simpa using add_mem (hg₀mem j) (Ideal.mul_mem_right _ _ htI)
  · have h0 : t ∈ Ideal.span (Set.range (Fin.cons t (fun j => g₀ j + t * c j) : Fin (n + 1) → X)) :=
      Ideal.subset_span ⟨0, by simp⟩
    rw [← hg₀]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have h1 : g₀ j + t * c j ∈ Ideal.span (Set.range (Fin.cons t (fun j => g₀ j + t * c j) : Fin (n + 1) → X)) :=
      Ideal.subset_span ⟨j.succ, by simp⟩
    simpa using sub_mem h1 (Ideal.mul_mem_right (c j) _ h0)
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using htn
    · simpa using mem_nonZeroDivisors_of_forall_minimalPrimes (hc j)

private lemma setOf_val_mem_range_eq {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {X : Subalgebra A K}
    {n : ℕ} (g : Fin n → X) : {f : X | (f : K) ∈ Set.range fun j => (g j : K)} = Set.range g := by
  ext f
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, Subtype.ext hj⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, rfl⟩

private lemma mem_span_range_val_iff' {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (X : Subalgebra A K)
    {n : ℕ} (g : Fin n → X) {f : K} (hf : f ∈ X) :
    f ∈ Submodule.span X (Set.range fun j => (g j : K)) ↔ (⟨f, hf⟩ : X) ∈ Ideal.span (Set.range g) := by
  rw [show (Set.range fun j => (g j : K)) = Subtype.val '' Set.range g from Set.range_comp _ _]
  exact mem_span_image_val_iff X _ hf

private lemma span_range_val_eq' {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (X R : Subalgebra A K)
    (hXR : X ≤ R) {n : ℕ} (g : Fin n → X) :
    Submodule.span R (Set.range fun j => (g j : K)) = Submodule.span R (Subtype.val '' (Ideal.span (Set.range g) : Set X)) := by
  rw [span_image_ideal_span X R hXR]
  rw [show (Set.range fun j => (g j : K)) = Subtype.val '' Set.range g from Set.range_comp _ _]

theorem exists_valuative_generators_of_core (hFG : IntegralClosureFiniteType.{u}) (hC : BoundAttainedAndSpansAgree.{u}) : ExistsSecondCenterGenerators.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hA hP
    mc cc hspan hnzd mn nnG hCov hLoc
  have hIS : Q.baseIdeal = IS := hR.1
  obtain ⟨hC1, hC2⟩ := hC k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hA hP
    mc cc hspan hnzd mn nnG hCov hLoc
  choose mJ g hg using fun (i : Fin mc) (l : Fin (mn i)) =>
    exists_nonZeroDivisor_generators_valuativeIdeal hFG k hft hred hP hIS cc hspan hnzd nnG i l
  refine ⟨mJ, fun i l j => (g i l j : K), ?_, ?_, ?_, ?_⟩
  · unfold ThirdGeneratorsCover
    refine ⟨fun i l j => ⟨(g i l j).2, mem_nonZeroDivisors_fraction_of_subalgebra _ ((hg i l).2 j)⟩,
      ⟨k₀ * d, fun i l a ha => ?_⟩, fun i l i' l' => ?_⟩
    · have hmem := algebraMap_mem_valuativeIdeal_of_mem_pow hP (secondChart (K := K) cc nnG i l) (hIS ▸ ha)
      rw [← (hg i l).1] at hmem
      exact (mem_span_range_val_iff' _ (g i l) _).mpr hmem
    · set R := Algebra.adjoin A ((secondChart (K := K) cc nnG i l : Set K) ∪ secondChart cc nnG i' l')
      have h1 : secondChart (K := K) cc nnG i l ≤ R := fun x hx => Algebra.subset_adjoin (Or.inl hx)
      have h2 : secondChart (K := K) cc nnG i' l' ≤ R := fun x hx => Algebra.subset_adjoin (Or.inr hx)
      rw [span_range_val_eq' _ R h1, span_range_val_eq' _ R h2, (hg i l).1, (hg i' l').1]
      exact hC2 i l i' l'
  · unfold ThirdGeneratorsValuative
    intro i l f hf
    change f ∈ Submodule.span (secondChart (K := K) cc nnG i l) (Set.range fun j => (g i l j : K)) ↔
      SatisfiesValuationBound S Ach J d (secondChart (K := K) cc nnG i l) ⟨f, hf⟩
    rw [mem_span_range_val_iff' _ (g i l) hf, (hg i l).1, mem_boundedValuationIdeal]
  · unfold GeneratorNormsMatchSections
    rintro ⟨i, l⟩ κ _ _ hκ P t P₀ hG hO
    obtain ⟨i₀, y, hy, f, hfI, hle⟩ := hC1 i l κ hκ P t P₀ hG hO
    refine ⟨i₀, y, hy, ?_⟩
    dsimp only
    rw [setOf_val_mem_range_eq]
    apply le_antisymm
    · refine Real.sSup_le ?_ (pow_nonneg (normOnSet_nonneg _ _) _)
      rintro _ ⟨f', ⟨j, rfl⟩, rfl⟩
      have hj : g i l j ∈ boundedValuationIdeal S Ach J d (secondChart (K := K) cc nnG i l) :=
        (hg i l).1 ▸ Ideal.subset_span ⟨j, rfl⟩
      exact mem_boundedValuationIdeal.mp hj κ hκ P t P₀ hG hO i₀ y hy
    · refine hle.trans (norm_le_sSup_of_mem_span P₀ _ ?_)
      rw [(hg i l).1]
      exact hfI
  · unfold GeneratorIdealsIntegrallyClosed
    rintro ⟨i, l⟩
    dsimp only
    rw [setOf_val_mem_range_eq, (hg i l).1]
    exact integralClosure_valuativeIdeal_eq S Ach J d _

end Desingularization.FunctorialResolution.ValuativeIdealBounds
