import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.DominationAndSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isIntegrallyClosed_mvPolynomial_fin (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | n + 1 => by
    haveI := isIntegrallyClosed_mvPolynomial_fin R n
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

theorem isIntegrallyClosed_mvPolynomial (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (ι : Type) [Fintype ι] :
    IsIntegrallyClosed (MvPolynomial ι R) := by
  haveI := isIntegrallyClosed_mvPolynomial_fin R (Fintype.card ι)
  exact IsIntegrallyClosed.of_equiv
    (MvPolynomial.renameEquiv R (Fintype.equivFin ι)).symm.toRingEquiv

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (A₀ : Subalgebra vk.integer K) (i : K →ₐ[k] K') {ι : Type} (v : ι → K')

def adjoinVariables : Subalgebra vk.integer K' := Algebra.adjoin vk.integer (i '' (A₀ : Set K) ∪ Set.range v)

noncomputable def evalVariables : MvPolynomial ι A₀ →+* K' :=
  MvPolynomial.eval₂Hom ((i : K →+* K').comp A₀.val.toRingHom) v

theorem evalVariables_injective (hv : AlgebraicIndependent i.fieldRange v) : Function.Injective (evalVariables A₀ i v) := by
  let ψ : A₀ →+* i.fieldRange :=
    (i.toRingHom.comp A₀.val.toRingHom).codRestrict i.fieldRange.toSubfield (fun c => ⟨c, rfl⟩)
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

theorem map_mem_adjoinVariables {c : K} (hc : c ∈ A₀) : i c ∈ adjoinVariables A₀ i v :=
  Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)

theorem variable_mem_adjoinVariables (a : ι) : v a ∈ adjoinVariables A₀ i v := Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)

theorem mem_adjoinVariables_iff_exists_evalVariables (x : K') : x ∈ adjoinVariables A₀ i v ↔ ∃ p, evalVariables A₀ i v p = x := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨MvPolynomial.C ⟨c, hc⟩, by simp [evalVariables]⟩
      · exact ⟨MvPolynomial.X a, by simp [evalVariables]⟩
    | algebraMap c =>
      have hc : i ((algebraMap vk.integer A₀ c : A₀) : K) = algebraMap vk.integer K' c :=
        (i.restrictScalars vk.integer).commutes c
      exact ⟨MvPolynomial.C (algebraMap vk.integer A₀ c), by simpa [evalVariables] using hc⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p + q, RingHom.map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p * q, map_mul _ _ _⟩
  · rintro ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C a => simpa [evalVariables] using map_mem_adjoinVariables A₀ i v a.2
    | add p q hp hq =>
      rw [RingHom.map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p j hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      simpa [evalVariables] using variable_mem_adjoinVariables A₀ i v j

theorem exists_mul_mem_adjoinVariables_of_mem_adjoin (P : K → Prop) (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a * b)) (hA : ∀ a, P a → a ∈ A₀)
    (S : Set K) (hS : ∀ y ∈ S, ∃ d, P d ∧ d * y ∈ A₀) :
    ∀ x ∈ Algebra.adjoin vk.integer (i '' S ∪ Set.range v), ∃ d, P d ∧ i d * x ∈ adjoinVariables A₀ i v := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨d, hd, hdy⟩ := hS y hy
      exact ⟨d, hd, by rw [← map_mul]; exact map_mem_adjoinVariables A₀ i v hdy⟩
    · exact ⟨1, h1, by rw [map_one, one_mul]; exact variable_mem_adjoinVariables A₀ i v a⟩
  | algebraMap c =>
    exact ⟨1, h1, by rw [map_one, one_mul]; exact Subalgebra.algebraMap_mem _ c⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hx⟩ := hx
    obtain ⟨d₂, hd₂, hy⟩ := hy
    refine ⟨d₁ * d₂, hmul _ _ hd₁ hd₂, ?_⟩
    have e : i (d₁ * d₂) * (x + y) = i d₂ * (i d₁ * x) + i d₁ * (i d₂ * y) := by
      rw [map_mul]; ring
    rw [e]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (map_mem_adjoinVariables A₀ i v (hA _ hd₂)) hx)
      (Subalgebra.mul_mem _ (map_mem_adjoinVariables A₀ i v (hA _ hd₁)) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hx⟩ := hx
    obtain ⟨d₂, hd₂, hy⟩ := hy
    refine ⟨d₁ * d₂, hmul _ _ hd₁ hd₂, ?_⟩
    have e : i (d₁ * d₂) * (x * y) = (i d₁ * x) * (i d₂ * y) := by
      rw [map_mul]; ring
    rw [e]
    exact Subalgebra.mul_mem _ hx hy

theorem exists_eq_div_adjoinVariables (hA₀ : GlobalPrincipalization.IsAffineChart A₀)
    (hV : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    ∀ x : K', ∃ a ∈ adjoinVariables A₀ i v, ∃ b ∈ adjoinVariables A₀ i v, b ≠ 0 ∧ x = a / b := by
  have hcd := exists_mul_mem_adjoinVariables_of_mem_adjoin A₀ i v (fun d => d ∈ A₀ ∧ d ≠ 0) ⟨A₀.one_mem, one_ne_zero⟩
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
  have hko : ∀ r ∈ Algebra.adjoin k (Set.range i ∪ Set.range v),
      r ∈ Algebra.adjoin vk.integer (Set.range i ∪ Set.range v) := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap c => exact Algebra.subset_adjoin (Or.inl ⟨algebraMap k K c, i.commutes c⟩)
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  obtain ⟨d₁, hd₁, h₁⟩ := hcd r (hko r hr)
  obtain ⟨d₂, hd₂, h₂⟩ := hcd t (hko t ht)
  have hi1 : i d₁ ≠ 0 := by simpa using hd₁.2
  have hi2 : i d₂ ≠ 0 := by simpa using hd₂.2
  refine ⟨i d₂ * (i d₁ * r), Subalgebra.mul_mem _ (map_mem_adjoinVariables A₀ i v hd₂.1) h₁,
    i d₁ * (i d₂ * t), Subalgebra.mul_mem _ (map_mem_adjoinVariables A₀ i v hd₁.1) h₂, by simp [hi1, hi2, ht0], ?_⟩
  field_simp

theorem adjoinVariables_fg [Finite ι] (hA₀ : A₀.FG) : (adjoinVariables A₀ i v).FG := by
  classical
  haveI := Fintype.ofFinite ι
  obtain ⟨S₀, hS₀⟩ := hA₀
  refine ⟨S₀.image i ∪ Finset.univ.image v, ?_⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hz
    rcases hz with ⟨c, hc, rfl⟩ | ⟨a, rfl⟩
    · exact map_mem_adjoinVariables A₀ i v (hS₀ ▸ Algebra.subset_adjoin hc)
    · exact variable_mem_adjoinVariables A₀ i v a
  · unfold adjoinVariables
    rw [Algebra.adjoin_le_iff]
    rintro z (⟨c, hc, rfl⟩ | ⟨a, rfl⟩)
    · have hc' : c ∈ Algebra.adjoin vk.integer (S₀ : Set K) := by rw [hS₀]; exact hc
      have hm : i c ∈ (Algebra.adjoin vk.integer (S₀ : Set K)).map (i.restrictScalars vk.integer) :=
        ⟨c, hc', rfl⟩
      rw [AlgHom.map_adjoin] at hm
      refine Algebra.adjoin_mono ?_ hm
      intro w hw
      simp only [Finset.coe_union, Finset.coe_image]
      exact Or.inl hw
    · refine Algebra.subset_adjoin ?_
      simp

theorem isNormal_adjoinVariables [Fintype ι] (hB : SpecLocalizationProperties vk) (hA₀ : GlobalPrincipalization.IsAffineChart A₀) (hV : IsPurelyTranscendentalBy i v) :
    IsNormal (adjoinVariables A₀ i v) := by
  haveI : IsIntegrallyClosed A₀ := (hB.chart hA₀).2.2.1
  haveI := isIntegrallyClosed_mvPolynomial A₀ ι
  let f : MvPolynomial ι A₀ →+* adjoinVariables A₀ i v :=
    (evalVariables A₀ i v).codRestrict (adjoinVariables A₀ i v) (fun p => (mem_adjoinVariables_iff_exists_evalVariables A₀ i v _).2 ⟨p, rfl⟩)
  have hbij : Function.Bijective f := by
    constructor
    · intro p q h
      apply evalVariables_injective A₀ i v hV.1
      have := congrArg (fun z : adjoinVariables A₀ i v => (z : K')) h
      simpa [f] using this
    · rintro ⟨x, hx⟩
      obtain ⟨p, rfl⟩ := (mem_adjoinVariables_iff_exists_evalVariables A₀ i v x).1 hx
      exact ⟨p, rfl⟩
  haveI : IsIntegrallyClosed (adjoinVariables A₀ i v) :=
    IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective f hbij)
  haveI : IsFractionRing (adjoinVariables A₀ i v) K' := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, ha, b, hb, -, rfl⟩ := exists_eq_div_adjoinVariables A₀ i v hA₀ hV.2 z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  intro x hx
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K')).1 hx
  exact y.2

theorem isAffineChart_adjoinVariables [Fintype ι] (hB : SpecLocalizationProperties vk) (hA₀ : GlobalPrincipalization.IsAffineChart A₀) (hV : IsPurelyTranscendentalBy i v) :
    GlobalPrincipalization.IsAffineChart (adjoinVariables A₀ i v) :=
  ⟨adjoinVariables_fg A₀ i v hA₀.1, exists_eq_div_adjoinVariables A₀ i v hA₀ hV.2, isNormal_adjoinVariables A₀ i v hB hA₀ hV⟩

theorem isPoint_of_isLocalizationOf_adjoin [Fintype ι] (hB : SpecLocalizationProperties vk) (hV : IsPurelyTranscendentalBy i v) {R : Subalgebra vk.integer K} (hR : IsPoint R)
    {S : Subalgebra vk.integer K'}
    (hS : IsLocalSubalgebra S) (hl : IsLocalizationOf (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ Set.range v)) S) :
    IsPoint S := by
  obtain ⟨A₀, hA₀, hRA₀⟩ := hR
  have hA₀R : A₀ ≤ R := ((hB.spec_iff.1 hRA₀).2).1
  have hloc₀ := ((hB.spec_iff.1 hRA₀).2).2
  have hAvS : adjoinVariables A₀ i v ≤ S := le_trans (Algebra.adjoin_mono
    (Set.union_subset_union_left _ (Set.image_mono hA₀R))) hl.1
  have hcd := exists_mul_mem_adjoinVariables_of_mem_adjoin A₀ i v (fun d => d ∈ A₀ ∧ IsUnitIn R d)
    ⟨A₀.one_mem, R.one_mem, one_ne_zero, by simp [R.one_mem]⟩
    (fun a b ha hb => ⟨A₀.mul_mem ha.1 hb.1, R.mul_mem ha.2.1 hb.2.1, mul_ne_zero ha.2.2.1 hb.2.2.1,
      by rw [mul_inv]; exact R.mul_mem ha.2.2.2 hb.2.2.2⟩) (fun a ha => ha.1) (R : Set K)
    (fun y hy => by
      obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc₀ y hy
      exact ⟨b, ⟨hb, hbU⟩, by field_simp [hbU.2.1]; exact ha⟩)
  have iU : ∀ d, IsUnitIn R d → IsUnitIn S (i d) := fun d hd =>
    ⟨hl.1 (Algebra.subset_adjoin (Or.inl ⟨d, hd.1, rfl⟩)), by simpa using hd.2.1,
      by rw [← map_inv₀]; exact hl.1 (Algebra.subset_adjoin (Or.inl ⟨d⁻¹, hd.2.2, rfl⟩))⟩
  refine ⟨adjoinVariables A₀ i v, isAffineChart_adjoinVariables A₀ i v hB hA₀ hV, hB.spec_iff.2 ⟨hS, hAvS, fun f hf => ?_⟩⟩
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hl.2 f hf
  obtain ⟨d₁, hd₁, h₁⟩ := hcd a ha
  obtain ⟨d₂, hd₂, h₂⟩ := hcd b hb
  have u₁ := iU d₁ hd₁.2
  have u₂ := iU d₂ hd₂.2
  refine ⟨i d₂ * (i d₁ * a), Subalgebra.mul_mem _ (map_mem_adjoinVariables A₀ i v hd₂.1) h₁,
    i d₁ * (i d₂ * b), Subalgebra.mul_mem _ (map_mem_adjoinVariables A₀ i v hd₁.1) h₂, ?_, ?_⟩
  · refine ⟨S.mul_mem u₁.1 (S.mul_mem u₂.1 hbU.1),
      mul_ne_zero u₁.2.1 (mul_ne_zero u₂.2.1 hbU.2.1), ?_⟩
    rw [mul_inv, mul_inv]
    exact S.mul_mem u₁.2.2 (S.mul_mem u₂.2.2 hbU.2.2)
  · field_simp [u₁.2.1, u₂.2.1, hbU.2.1]
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
