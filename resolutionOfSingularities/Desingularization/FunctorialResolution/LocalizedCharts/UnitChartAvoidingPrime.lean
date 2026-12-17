import Desingularization.FunctorialResolution.LocalizedCharts.RatioPrimeIdeal
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.NonZeroDivisorGenerators
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartMembership
import Desingularization.StatementDefinitionsSupplement
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.LocalizedCharts

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.NormalizedBlowupCharts

private lemma mem_relIntegralClosure_of_mem' {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    {D : Subalgebra A K} {x : K} (hx : x ∈ D) : x ∈ relIntegralClosure D := by
  show x ∈ Subalgebra.restrictScalars A (integralClosure D K)
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (R := D) (A := K) (x := ⟨x, hx⟩)

private lemma mul_mem_of_mem_span' {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    {S T : Subalgebra A K} (hST : S ≤ T) {G : Set K} {c : K} (hG : ∀ n ∈ G, n * c ∈ T)
    {x : K} (hx : x ∈ Submodule.span S G) : x * c ∈ T := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hG y hy
  | zero => rw [zero_mul]; exact T.zero_mem
  | add y z _ _ hy hz => rw [add_mul]; exact T.add_mem hy hz
  | smul s y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    exact T.mul_mem (hST s.2) hy

private lemma mem_span_of_le' {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    {S T : Subalgebra A K} (hST : S ≤ T) {G : Set K} {x : K} (hx : x ∈ Submodule.span S G) :
    x ∈ Submodule.span T G := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul s y _ hy =>
    have h : s • y = (⟨s, hST s.2⟩ : T) • y := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [h]
    exact Submodule.smul_mem _ _ hy

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem exists_unit_chart_avoiding_prime [IsLocalization (nonZeroDivisors A) K] [IsNoetherianRing K] [IsReduced K] {C : Type u} [CommRing C]
    (φ : C →+* K) (I₀ : Ideal C) (R₁ R₂ : Subalgebra A K) {m : ℕ} (nG : Fin m → K) (l : Fin m)
    (hφR : ∀ a, φ a ∈ R₂) (hg₁n : nG l ∈ nonZeroDivisors K) (t₁ t₂ : K) (ht₁ : t₁ ∈ R₁) (ht₂ : t₂ ∈ R₂)
    (hu₁ : IsUnit t₁) (hu₂ : IsUnit t₂) (hB : _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₁ t₁ = _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₂ t₂)
    (h12 : ∀ n ∈ Set.range nG, n ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₂ t₂) (φ '' (I₀ : Set C)))
    (h21 : ∀ n ∈ φ '' (I₀ : Set C), n ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₂ t₂) (Set.range nG))
    (P : Ideal (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l)))) (hPp : P.IsPrime)
    (ht₁P : ∀ h, (⟨t₁, h⟩ : relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) ∉ P) :
    ∃ g ∈ I₀, φ g ∈ nonZeroDivisors K ∧ ∃ (t : K) (ht : t ∈ relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) (t' : K),
      (⟨t, ht⟩ : relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) ∉ P ∧ t ∈ nonZeroDivisors K ∧
      t' ∈ nonZeroDivisors K ∧ t' ∈ relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g)) ∧
      _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t = _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t' := by
  classical
  have := hPp
  have hR₁D : ∀ x ∈ R₁, x ∈ (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) := fun x hx =>
    mem_relIntegralClosure_of_mem' (Algebra.subset_adjoin (Or.inl hx))
  have ht₁D : t₁ ∈ (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) := hR₁D _ ht₁
  have hg₁u : IsUnit (nG l) := isUnit_of_mem_nonZeroDivisors (A := A) hg₁n
  have hB₁ : LocalizedCharts.adjoinInverse R₁ t₁ ≤ LocalizedCharts.adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t₁ :=
    LocalizedCharts.adjoinInverse_le (fun x hx => LocalizedCharts.le_adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t₁ (hR₁D x hx))
      (LocalizedCharts.inverse_mem_adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t₁)
  have hB₂ : LocalizedCharts.adjoinInverse R₂ t₂ ≤ LocalizedCharts.adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t₁ := hB ▸ hB₁
  have hBD : ∀ b ∈ LocalizedCharts.adjoinInverse R₂ t₂, ∃ n, t₁ ^ n * b ∈ (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) := fun b hb =>
    (LocalizedCharts.mem_adjoinInverse_iff ht₁D hu₁).1 (hB₂ hb)
  have hφ : ∀ a, ∃ n, t₁ ^ n * φ a ∈ (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) := fun a =>
    hBD _ (LocalizedCharts.le_adjoinInverse R₂ t₂ (hφR a))
  have hl : nG l ∈ Submodule.span (LocalizedCharts.adjoinInverse R₂ t₂) (φ '' (I₀ : Set C)) :=
    h12 _ ⟨l, rfl⟩
  have hnot := not_le_ratioPrimeIdeal (T := (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l)))) P φ I₀ ht₁D (ht₁P ht₁D) hg₁u hφ hBD hl
  have hmin := not_le_comap_minimalPrimes (A := A) φ I₀ hg₁n hl
  obtain ⟨g, hgI, hgBad, hgnz⟩ := exists_mem_avoiding_nonZeroDivisor φ I₀ _ hnot hmin
  have hgu : IsUnit (φ g) := isUnit_of_mem_nonZeroDivisors (A := A) hgnz
  have h21' : ∀ n ∈ φ '' (I₀ : Set C),
      n ∈ Submodule.span (LocalizedCharts.adjoinInverse R₁ t₁) (Set.range nG) := by
    rw [hB]; exact h21
  have hratio₁ : φ g * Ring.inverse (nG l) ∈ LocalizedCharts.adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t₁ := by
    refine mul_mem_of_mem_span' hB₁ ?_ (h21' (φ g) ⟨g, hgI, rfl⟩)
    rintro _ ⟨j, rfl⟩
    exact LocalizedCharts.le_adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t₁
      (mem_relIntegralClosure_of_mem' (Algebra.subset_adjoin (Or.inr ⟨nG j, ⟨j, rfl⟩, rfl⟩)))
  obtain ⟨a, ha⟩ := (LocalizedCharts.mem_adjoinInverse_iff ht₁D hu₁).1 hratio₁
  have hR₂D : ∀ x ∈ R₂, x ∈ (relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) := fun x hx =>
    mem_relIntegralClosure_of_mem' (Algebra.subset_adjoin (Or.inl hx))
  have ht₂D : t₂ ∈ (relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) := hR₂D _ ht₂
  have hB₂' : LocalizedCharts.adjoinInverse R₂ t₂ ≤ LocalizedCharts.adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t₂ :=
    LocalizedCharts.adjoinInverse_le (fun x hx => LocalizedCharts.le_adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t₂ (hR₂D x hx))
      (LocalizedCharts.inverse_mem_adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t₂)
  have hratio₂ : nG l * Ring.inverse (φ g) ∈ LocalizedCharts.adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t₂ := by
    refine mul_mem_of_mem_span' hB₂' ?_ hl
    rintro _ ⟨y, hy, rfl⟩
    exact LocalizedCharts.le_adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t₂
      (mem_relIntegralClosure_of_mem' (Algebra.subset_adjoin (Or.inr ⟨φ y, ⟨y, hy, rfl⟩, rfl⟩)))
  obtain ⟨b, hb⟩ := (LocalizedCharts.mem_adjoinInverse_iff ht₂D hu₂).1 hratio₂
  have hP : (⟨t₁ ^ a * (φ g * Ring.inverse (nG l)), ha⟩ : (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l)))) ∉ P := by
    intro hmem
    apply hgBad
    refine (mem_ratioPrimeIdeal_iff P φ I₀ ht₁D (nG l) hφ g).2 ⟨hgI, ?_⟩
    unfold PowerMultipleInPrime
    exact ⟨a, ha, hmem⟩
  have hchart := exists_chart_localization_mem ht₁ ht₂ hu₁ hu₂ hg₁u hgu hB h12 h21' a b ha hb
  refine ⟨g, hgI, hgnz, t₁ * (t₁ ^ a * (φ g * Ring.inverse (nG l))), Subalgebra.mul_mem (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) ht₁D ha,
    t₂ * (t₂ ^ b * (nG l * Ring.inverse (φ g))), ?_, ?_, ?_, Subalgebra.mul_mem (relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) ht₂D hb, hchart⟩
  · intro hmem
    have hmem' : (⟨t₁, ht₁D⟩ : (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l)))) * ⟨_, ha⟩ ∈ P := hmem
    rcases hPp.mem_or_mem hmem' with h | h
    · exact ht₁P ht₁D h
    · exact hP h
  · exact (hu₁.mul ((hu₁.pow a).mul (hgu.mul hg₁u.ringInverse))).mem_nonZeroDivisors
  · exact (hu₂.mul ((hu₂.pow b).mul (hg₁u.mul hgu.ringInverse))).mem_nonZeroDivisors

end

theorem localizedChartCondition_of (hXX : DoubleChartLocalization.{u}) (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K]
    [Algebra A K] [IsLocalization (nonZeroDivisors A) K] (hft : Algebra.FiniteType k A) (hred : IsReduced A)
    (𝔠 IS : Ideal A) (Q : BigradedData A K) (s : Finset ℕ) (e : ℕ → K) (hR : IsReesData Q 𝔠 IS) (mc : ℕ) (cc : Fin mc → A)
    (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS)) (hnzd : ∀ i, cc i ∈ nonZeroDivisors A) (mn : Fin mc → ℕ)
    (nnG : ∀ i, Fin (mn i) → K) (hN : SecondGeneratorsCover IS cc nnG) (hT : SecondGeneratorsMatchCharts k Q 𝔠 IS s e cc nnG) :
    SecondChartsLocalizeDoubleCharts k Q 𝔠 IS s e cc nnG := by
  classical
  intro i l 𝔓 h𝔓 _hIS
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsReduced A := hred
  have : IsNoetherianRing K := IsLocalization.isNoetherianRing (nonZeroDivisors A) K inferInstance
  have : IsReduced K := isReduced_localizationPreserves (nonZeroDivisors A) K hred
  have hcci : cc i ∈ 𝔠 * (𝔠 * IS) := hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨a, cg, hcg, hcgnz⟩ :=
    exists_nonZeroDivisor_generators 𝔠 (Ideal.mul_le_left hcci) (hnzd i)
  obtain ⟨b, cg', hcg', hcg'nz⟩ :=
    exists_nonZeroDivisor_generators (𝔠 * IS) (Ideal.mul_le_right hcci) (hnzd i)
  have hprod : ∀ (j : Fin a) (j' : Fin b), cg j * cg' j' ∈ nonZeroDivisors A := fun j j' =>
    Submonoid.mul_mem _ (hcgnz j) (hcg'nz j')
  have hle : centerChart (K := K) cc (cc i) ≤ secondChart cc nnG i l := fun x hx =>
    mem_relIntegralClosure_of_mem' (Algebra.subset_adjoin (Or.inl hx))
  let 𝔮 : Ideal (centerChart (K := K) cc (cc i)) := 𝔓.comap (Subalgebra.inclusion hle)
  have h𝔮 : 𝔮.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨hX1, -⟩ := hXX A K 𝔠 IS mc cc hspan hnzd
  obtain ⟨j, j', t₁, ht₁, t₂, ht₁𝔮, ht₁nz, ht₂nz, ht₂, hB⟩ := hX1 a b cg cg' hcg hcg' hprod i 𝔮 h𝔮
  have hcmem : cg j ∈ 𝔠 := by rw [← hcg]; exact Ideal.subset_span ⟨j, rfl⟩
  have hc'mem : cg' j' ∈ 𝔠 * IS := by rw [← hcg']; exact Ideal.subset_span ⟨j', rfl⟩
  have hc := algebraMap_mem_firstReesDegree hR hcmem
  have hc' := algebraMap_mem_secondReesDegree hR hc'mem
  have hnz := hprod j j'
  obtain ⟨ρ, hρ⟩ :=
    normalizedBlowupChart_embeds_reesChart A K 𝔠 IS Q hR (cg j) (cg' j') hc hc' hcmem hc'mem
  let φ : normalizedBlowupChart (𝔠 * (𝔠 * IS)) (cg j * cg' j') →+* K :=
    (awayToFraction (cg j * cg' j') hnz).comp
      (normalizedBlowupChart (𝔠 * (𝔠 * IS)) (cg j * cg' j')).val.toRingHom
  have hφR : ∀ y, φ y ∈ centerChart (K := K) cc (cg j * cg' j') := fun y =>
    toFraction_mem_chart cc hspan (cg j * cg' j') hnz y
  have hMatch := hT i (cg j) (cg' j') hc hc' hcmem hc'mem hnz ρ hρ
  have hS₁ : Algebra.adjoin A ((centerChart (K := K) cc (cc i) : Set K) ∪ (centerChart (K := K) cc (cg j * cg' j') : Set K)) ≤
      LocalizedCharts.adjoinInverse (centerChart (K := K) cc (cg j * cg' j')) t₂ := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro x hx
      have hx' : x ∈ LocalizedCharts.adjoinInverse (centerChart (K := K) cc (cc i)) t₁ :=
        LocalizedCharts.le_adjoinInverse _ _ hx
      exact (show LocalizedCharts.adjoinInverse (centerChart (K := K) cc (cc i)) t₁ =
        LocalizedCharts.adjoinInverse (centerChart (K := K) cc (cg j * cg' j')) t₂ from hB) ▸ hx'
    · intro x hx
      exact LocalizedCharts.le_adjoinInverse _ _ hx
  have h12 : ∀ n ∈ Set.range (nnG i), n ∈ Submodule.span
      (LocalizedCharts.adjoinInverse (centerChart (K := K) cc (cg j * cg' j')) t₂)
      (φ '' ((Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e) : Ideal _) : Set _)) := by
    intro n hn
    refine mem_span_of_le' hS₁ ?_
    have : n ∈ Submodule.span (Algebra.adjoin A ((centerChart (K := K) cc (cc i) : Set K) ∪
        (centerChart (K := K) cc (cg j * cg' j') : Set K))) (Set.range (nnG i)) := Submodule.subset_span hn
    rw [hMatch] at this
    exact this
  have h21 : ∀ n ∈ φ '' ((Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e) : Ideal _) : Set _),
      n ∈ Submodule.span (LocalizedCharts.adjoinInverse (centerChart (K := K) cc (cg j * cg' j')) t₂)
        (Set.range (nnG i)) := by
    intro n hn
    refine mem_span_of_le' hS₁ ?_
    rw [hMatch]
    exact Submodule.subset_span hn
  have ht₁P : ∀ h, (⟨t₁, h⟩ : secondChart cc nnG i l) ∉ 𝔓 := by
    intro h hmem
    apply ht₁𝔮
    have he : Subalgebra.inclusion hle ⟨t₁, ht₁⟩ = ⟨t₁, h⟩ := Subtype.ext rfl
    exact Ideal.mem_comap.2 (he ▸ hmem)
  obtain ⟨g, hgI, hgnz, t, ht, t', htP, htnz, ht'nz, ht', heq⟩ :=
    exists_unit_chart_avoiding_prime (A := A) (K := K) φ
      (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) (centerChart (K := K) cc (cc i))
      (centerChart (K := K) cc (cg j * cg' j')) (nnG i) l hφR (hN.1 i l).2 t₁ t₂ ht₁ ht₂
      (isUnit_of_mem_nonZeroDivisors (A := A) ht₁nz) (isUnit_of_mem_nonZeroDivisors (A := A) ht₂nz)
      hB h12 h21 𝔓 h𝔓 ht₁P
  refine ⟨cg j, cg' j', hc, hc', hcmem, hc'mem, hnz, ρ, hρ, g, hgI, hgnz, t, ht, t', htP, htnz,
    ht'nz, ?_⟩
  exact ⟨ht', heq⟩

end Desingularization.FunctorialResolution.LocalizedCharts
