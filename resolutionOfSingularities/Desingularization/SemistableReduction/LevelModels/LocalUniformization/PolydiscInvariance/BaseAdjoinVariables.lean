import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AdjoinVariablesNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AdjoinVariablesLocalization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isIntegrallyClosed_mvPolynomial_fin (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | n + 1 => by
    haveI := isIntegrallyClosed_mvPolynomial_fin R n
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (A₀ : Subalgebra vk.integer K) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K')

def baseAdjoinVariables : Subalgebra vk.integer K' := Algebra.adjoin vk.integer (i '' (A₀ : Set K) ∪ Set.range v)

noncomputable def evalVariables : MvPolynomial (Fin s) A₀ →+* K' :=
  MvPolynomial.eval₂Hom ((i : K →+* K').comp A₀.val.toRingHom) v

lemma evalVariables_injective (hv : AlgebraicIndependent i.fieldRange v) : Function.Injective (evalVariables A₀ i v) := by
  let ψ : A₀ →+* i.fieldRange := (i.toRingHom.comp A₀.val.toRingHom).codRestrict i.fieldRange.toSubfield
    (fun c => ⟨c, rfl⟩)
  have hψ : Function.Injective ψ := by
    intro a b h
    apply Subtype.ext
    have := congrArg (fun z : i.fieldRange => (z : K')) h
    simpa [ψ] using i.toRingHom.injective this
  have heq : ∀ p, evalVariables A₀ i v p = MvPolynomial.aeval v (MvPolynomial.map ψ p) := by
    intro p
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  intro p q h
  rw [heq, heq] at h
  exact MvPolynomial.map_injective ψ hψ (hv h)

lemma map_mem_baseAdjoinVariables {c : K} (hc : c ∈ A₀) : i c ∈ baseAdjoinVariables A₀ i v := Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)
lemma variable_mem_baseAdjoinVariables (a : Fin s) : v a ∈ baseAdjoinVariables A₀ i v := Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)

lemma mem_baseAdjoinVariables_iff_exists_evalVariables (x : K') : x ∈ baseAdjoinVariables A₀ i v ↔ ∃ p, evalVariables A₀ i v p = x := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨MvPolynomial.C ⟨c, hc⟩, by simp [evalVariables]⟩
      · exact ⟨MvPolynomial.X a, by simp [evalVariables]⟩
    | algebraMap c => exact ⟨MvPolynomial.C (algebraMap vk.integer A₀ c), by
        simp only [evalVariables, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]; exact i.commutes (c : k)⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, RingHom.map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, map_mul _ _ _⟩
  · rintro ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C a => simpa [evalVariables] using map_mem_baseAdjoinVariables A₀ i v a.2
    | add p q hp hq => rw [RingHom.map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p j hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      simpa [evalVariables] using variable_mem_baseAdjoinVariables A₀ i v j
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (A₀ : Subalgebra vk.integer K) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K')

lemma exists_mul_mem_baseAdjoinVariables_of_mem_adjoin (P : K → Prop) (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a * b)) (hA : ∀ a, P a → a ∈ A₀)
    (S : Set K) (hS : ∀ y ∈ S, ∃ d, P d ∧ d * y ∈ A₀) :
    ∀ x ∈ Algebra.adjoin vk.integer (i '' S ∪ Set.range v), ∃ d, P d ∧ i d * x ∈ baseAdjoinVariables A₀ i v := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨d, hd, hdy⟩ := hS y hy
      exact ⟨d, hd, by rw [← map_mul]; exact map_mem_baseAdjoinVariables A₀ i v hdy⟩
    · exact ⟨1, h1, by rw [map_one, one_mul]; exact variable_mem_baseAdjoinVariables A₀ i v a⟩
  | algebraMap c => exact ⟨1, h1, by rw [map_one, one_mul]; exact Subalgebra.algebraMap_mem _ c⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hx⟩ := hx; obtain ⟨d₂, hd₂, hy⟩ := hy
    refine ⟨d₁ * d₂, hmul _ _ hd₁ hd₂, ?_⟩
    have : i (d₁ * d₂) * (x + y) = i d₂ * (i d₁ * x) + i d₁ * (i d₂ * y) := by rw [map_mul]; ring
    rw [this]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (map_mem_baseAdjoinVariables A₀ i v (hA _ hd₂)) hx)
      (Subalgebra.mul_mem _ (map_mem_baseAdjoinVariables A₀ i v (hA _ hd₁)) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hx⟩ := hx; obtain ⟨d₂, hd₂, hy⟩ := hy
    refine ⟨d₁ * d₂, hmul _ _ hd₁ hd₂, ?_⟩
    have : i (d₁ * d₂) * (x * y) = (i d₁ * x) * (i d₂ * y) := by rw [map_mul]; ring
    rw [this]; exact Subalgebra.mul_mem _ hx hy

lemma exists_eq_div_baseAdjoinVariables (hA₀ : GlobalPrincipalization.IsAffineChart A₀) (hV : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    ∀ x : K', ∃ a ∈ baseAdjoinVariables A₀ i v, ∃ b ∈ baseAdjoinVariables A₀ i v, b ≠ 0 ∧ x = a / b := by
  have hcd := exists_mul_mem_baseAdjoinVariables_of_mem_adjoin A₀ i v (fun d => d ∈ A₀ ∧ d ≠ 0) ⟨A₀.one_mem, one_ne_zero⟩
    (fun a b ha hb => ⟨A₀.mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩) (fun a ha => ha.1) Set.univ
    (fun y _ => by
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA₀.2.1 y
      exact ⟨b, ⟨hb, hb0⟩, by field_simp; exact ha⟩)
  rw [Set.image_univ] at hcd
  intro x
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV]; trivial
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  by_cases ht0 : t = 0
  · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp [ht0]⟩
  have hko : ∀ z ∈ Algebra.adjoin k (Set.range i ∪ Set.range v), z ∈ Algebra.adjoin vk.integer (Set.range i ∪ Set.range v) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap c => exact Algebra.subset_adjoin (Or.inl ⟨algebraMap k K c, i.commutes c⟩)
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  obtain ⟨d₁, hd₁, h₁⟩ := hcd r (hko r hr)
  obtain ⟨d₂, hd₂, h₂⟩ := hcd t (hko t ht)
  have hi1 : i d₁ ≠ 0 := by simpa using hd₁.2
  have hi2 : i d₂ ≠ 0 := by simpa using hd₂.2
  refine ⟨i d₂ * (i d₁ * r), Subalgebra.mul_mem _ (map_mem_baseAdjoinVariables A₀ i v hd₂.1) h₁,
    i d₁ * (i d₂ * t), Subalgebra.mul_mem _ (map_mem_baseAdjoinVariables A₀ i v hd₁.1) h₂, by simp [hi1, hi2, ht0], ?_⟩
  field_simp

lemma baseAdjoinVariables_fg (hA₀ : A₀.FG) : (baseAdjoinVariables A₀ i v).FG := by
  classical
  obtain ⟨S₀, hS₀⟩ := hA₀
  refine ⟨S₀.image i ∪ Finset.univ.image v, ?_⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hz
    rcases hz with ⟨c, hc, rfl⟩ | ⟨a, rfl⟩
    · exact map_mem_baseAdjoinVariables A₀ i v (hS₀ ▸ Algebra.subset_adjoin hc)
    · exact variable_mem_baseAdjoinVariables A₀ i v a
  · unfold baseAdjoinVariables
    rw [Algebra.adjoin_le_iff]
    rintro z (⟨c, hc, rfl⟩ | ⟨a, rfl⟩)
    · have hc' : c ∈ Algebra.adjoin vk.integer (S₀ : Set K) := by rw [hS₀]; exact hc
      have : i c ∈ (Algebra.adjoin vk.integer (S₀ : Set K)).map (i.restrictScalars vk.integer) := ⟨c, hc', rfl⟩
      rw [AlgHom.map_adjoin] at this
      refine Algebra.adjoin_mono ?_ this
      intro w hw
      simp only [Finset.coe_union, Finset.coe_image]
      exact Or.inl hw
    · refine Algebra.subset_adjoin ?_
      simp
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma baseAdjoinVariables_isNormal (hB : SpecLocalizationProperties vk) (A₀ : Subalgebra vk.integer K) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K')
    (hA₀ : GlobalPrincipalization.IsAffineChart A₀) (hV : IsPurelyTranscendentalBy i v) : IsNormal (baseAdjoinVariables A₀ i v) := by
  haveI : IsIntegrallyClosed A₀ := (hB.chart hA₀).2.2.1
  haveI := isIntegrallyClosed_mvPolynomial_fin A₀ s
  let f : MvPolynomial (Fin s) A₀ →+* baseAdjoinVariables A₀ i v :=
    (evalVariables A₀ i v).codRestrict (baseAdjoinVariables A₀ i v) (fun p => (mem_baseAdjoinVariables_iff_exists_evalVariables A₀ i v _).2 ⟨p, rfl⟩)
  have hbij : Function.Bijective f := by
    constructor
    · intro p q h
      apply evalVariables_injective A₀ i v hV.1
      have := congrArg (fun z : baseAdjoinVariables A₀ i v => (z : K')) h
      simpa [f] using this
    · rintro ⟨x, hx⟩
      obtain ⟨p, rfl⟩ := (mem_baseAdjoinVariables_iff_exists_evalVariables A₀ i v x).1 hx
      exact ⟨p, rfl⟩
  haveI : IsIntegrallyClosed (baseAdjoinVariables A₀ i v) := IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective f hbij)
  haveI : IsFractionRing (baseAdjoinVariables A₀ i v) K' := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, ha, b, hb, -, rfl⟩ := exists_eq_div_baseAdjoinVariables A₀ i v hA₀ hV.2 z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  intro x hx
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K')).1 hx
  exact y.2

lemma baseAdjoinVariables_isAffineChart (hB : SpecLocalizationProperties vk) (A₀ : Subalgebra vk.integer K) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K')
    (hA₀ : GlobalPrincipalization.IsAffineChart A₀) (hV : IsPurelyTranscendentalBy i v) : GlobalPrincipalization.IsAffineChart (baseAdjoinVariables A₀ i v) :=
  ⟨baseAdjoinVariables_fg A₀ i v hA₀.1, exists_eq_div_baseAdjoinVariables A₀ i v hA₀ hV.2, baseAdjoinVariables_isNormal hB A₀ i v hA₀ hV⟩
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {η : SeminormPoint vk K} {η' : SeminormPoint vk K'}
  (C : FramedSemistableRing η) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'}
  (hres : IsRestriction i η' η) (hv : ∀ a, IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) (hB : SpecLocalizationProperties vk)

include hB in
lemma adjoinVariablesLocalization_isPoint (hV : IsPurelyTranscendentalBy i v) : IsPoint (adjoinVariablesLocalization C hres hv) := by
  obtain ⟨A₀, hA₀, hRA₀⟩ := C.pt
  have hA₀R : A₀ ≤ C.R := ((hB.spec_iff.1 hRA₀).2).1
  have hloc₀ := ((hB.spec_iff.1 hRA₀).2).2
  have hAvR : baseAdjoinVariables A₀ i v ≤ adjoinVariablesLocalization C hres hv := by
    refine le_trans ?_ (adjoinVariables_le_adjoinVariablesLocalization C hres hv)
    exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hA₀R))
  have hcd := exists_mul_mem_baseAdjoinVariables_of_mem_adjoin A₀ i v (fun d => d ∈ A₀ ∧ IsUnitIn C.R d) ⟨A₀.one_mem, C.R.one_mem, one_ne_zero, by simp [C.R.one_mem]⟩
    (fun a b ha hb => ⟨A₀.mul_mem ha.1 hb.1, C.R.mul_mem ha.2.1 hb.2.1, mul_ne_zero ha.2.2.1 hb.2.2.1,
      by rw [mul_inv]; exact C.R.mul_mem ha.2.2.2 hb.2.2.2⟩) (fun a ha => ha.1) (C.R : Set K)
    (fun y hy => by
      obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc₀ y hy
      exact ⟨b, ⟨hb, hbU⟩, by field_simp [hbU.2.1]; exact ha⟩)
  refine ⟨baseAdjoinVariables A₀ i v, baseAdjoinVariables_isAffineChart hB A₀ i v hA₀ hV, hB.spec_iff.2 ⟨adjoinVariablesLocalization_isLocalSubalgebra C hres hv hB, hAvR, fun f hf => ?_⟩⟩
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 (adjoinVariablesLocalization_mem_spec C hres hv)).2).2 _ hf
  obtain ⟨d₁, hd₁, h₁⟩ := hcd a ha
  obtain ⟨d₂, hd₂, h₂⟩ := hcd b hb
  have u₁ := isUnitIn_map_adjoinVariablesLocalization C hres hv hd₁.2
  have u₂ := isUnitIn_map_adjoinVariablesLocalization C hres hv hd₂.2
  refine ⟨i d₂ * (i d₁ * a), Subalgebra.mul_mem _ (map_mem_baseAdjoinVariables A₀ i v hd₂.1) h₁,
    i d₁ * (i d₂ * b), Subalgebra.mul_mem _ (map_mem_baseAdjoinVariables A₀ i v hd₁.1) h₂, ?_, ?_⟩
  · refine ⟨(adjoinVariablesLocalization C hres hv).mul_mem u₁.1 ((adjoinVariablesLocalization C hres hv).mul_mem u₂.1 hbU.1),
      mul_ne_zero u₁.2.1 (mul_ne_zero u₂.2.1 hbU.2.1), ?_⟩
    rw [mul_inv, mul_inv]
    exact (adjoinVariablesLocalization C hres hv).mul_mem u₁.2.2 ((adjoinVariablesLocalization C hres hv).mul_mem u₂.2.2 hbU.2.2)
  · field_simp [u₁.2.1, u₂.2.1, hbU.2.1]
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AdjoinVariablesLocalization
