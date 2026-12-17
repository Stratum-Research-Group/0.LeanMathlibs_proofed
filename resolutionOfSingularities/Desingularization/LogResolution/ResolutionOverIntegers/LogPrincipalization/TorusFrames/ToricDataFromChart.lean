import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToricDataAtTorsorBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MatchingHomogeneousOutside
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BoundaryRegularOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace ToricMonomialAlgebra

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem isUnitIn_mul {R : Subalgebra Λ K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) := by
  refine ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact mul_mem ha.2.2 hb.2.2

theorem exists_le_away_of_fg_le_localizationAt {A B : Subalgebra Λ K} (hA : A.FG) {q : Ideal B} (hq : q.IsPrime) (hle : A ≤ localizationAt B q) :
    ∃ t : B, t ∉ q ∧ A ≤ away B (t : K) := by
  classical
  have hq0 : ∀ b : B, b ∉ q → (b : K) ≠ 0 := fun b hb h0 => hb (by
    have : b = 0 := Subtype.ext h0
    rw [this]; exact q.zero_mem)
  have hqm : ∀ b₁ b₂ : B, b₁ ∉ q → b₂ ∉ q → b₁ * b₂ ∉ q :=
    fun b₁ b₂ h₁ h₂ h => (hq.mem_or_mem h).elim h₁ h₂
  have hone : (1 : B) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h)
  let T : Subalgebra Λ K :=
    { carrier := {x | ∃ a b : B, b ∉ q ∧ x = (a : K) / (b : K)}
      mul_mem' := by
        intro x y hx hy
        obtain ⟨a₁, b₁, h₁, rfl⟩ := hx
        obtain ⟨a₂, b₂, h₂, rfl⟩ := hy
        refine ⟨a₁ * a₂, b₁ * b₂, hqm _ _ h₁ h₂, ?_⟩
        rw [Subalgebra.coe_mul, Subalgebra.coe_mul, div_mul_div_comm]
      add_mem' := by
        intro x y hx hy
        obtain ⟨a₁, b₁, h₁, rfl⟩ := hx
        obtain ⟨a₂, b₂, h₂, rfl⟩ := hy
        refine ⟨a₁ * b₂ + b₁ * a₂, b₁ * b₂, hqm _ _ h₁ h₂, ?_⟩
        rw [div_add_div _ _ (hq0 _ h₁) (hq0 _ h₂)]
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
      algebraMap_mem' := fun r => ⟨algebraMap Λ B r, 1, hone, by
        first
          | simp
          | (rw [Subalgebra.coe_one, div_one]; rfl)⟩ }
  have hT : ∀ y : K, (∃ a b : B, b ∉ q ∧ y = (a : K) / (b : K)) → y ∈ T := fun y h => h
  have hmem : ∀ y ∈ localizationAt B q, ∃ a b : B, b ∉ q ∧ y = (a : K) / (b : K) := by
    have hle' : localizationAt B q ≤ T := by
      unfold localizationAt
      refine Algebra.adjoin_le ?_
      rintro y (hy | ⟨b, hb, rfl⟩)
      · exact hT _ ⟨⟨y, hy⟩, 1, hone, by simp⟩
      · exact hT _ ⟨1, b, hb, by simp⟩
    intro y hy
    exact hle' hy
  obtain ⟨S, hS⟩ := hA
  have hx : ∀ x : S, ∃ ab : B × B, ab.2 ∉ q ∧ (x : K) = ab.1 / ab.2 := fun x => by
    have hxA : (x : K) ∈ A := by rw [← hS]; exact Algebra.subset_adjoin x.2
    obtain ⟨a, b, hb, e⟩ := hmem _ (hle hxA)
    exact ⟨(a, b), hb, e⟩
  choose ab hab using hx
  let t : B := ∏ x, (ab x).2
  have ht : t ∉ q := by
    intro h
    have := hq
    obtain ⟨x, -, hx⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact (hab x).1 hx
  have hne : ∀ b : B, b ∉ q → (b : K) ≠ 0 := fun b hb h0 => hb (by
    have : b = 0 := Subtype.ext h0
    rw [this]; exact q.zero_mem)
  refine ⟨t, ht, ?_⟩
  rw [← hS, Algebra.adjoin_le_iff]
  intro x hxS
  have htB : (t : K) ∈ B := t.2
  rw [SetLike.mem_coe]
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff htB (hne t ht)]
  refine ⟨1, ?_⟩
  let x' : S := ⟨x, hxS⟩
  have hxx : x = ((ab x').1 : K) / ((ab x').2 : K) := (hab x').2
  rw [hxx, pow_one]
  have e : (t : K) = ((ab x').2 : K) * ((∏ y ∈ Finset.univ.erase x', (ab y).2 : B) : K) := by
    rw [← Subalgebra.coe_mul, Finset.mul_prod_erase _ (fun y => (ab y).2) (Finset.mem_univ x')]
  rw [e]
  have h0 := hne _ (hab x').1
  have : ((ab x').2 : K) * ((∏ y ∈ Finset.univ.erase x', (ab y).2 : B) : K) * (((ab x').1 : K) / ((ab x').2 : K)) =
      ((∏ y ∈ Finset.univ.erase x', (ab y).2 : B) : K) * ((ab x').1 : K) := by
    field_simp
  rw [this]
  exact mul_mem (Subtype.mem _) (Subtype.mem _)

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra Λ K} {q : Ideal A} {b : A} (hb : b ∉ q) :
    IsUnitIn (localizationAt A q) (b : K) := by
  refine ⟨Algebra.subset_adjoin (Or.inl b.2), fun h0 => hb ?_, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩
  have : b = 0 := Subtype.ext h0
  rw [this]; exact q.zero_mem

theorem exists_spec_away_subset_spec_of_mem_spec {B A₁ : Subalgebra Λ K} (hB : B.FG) (hA : A₁.FG) {R : Subalgebra Λ K} (hRB : R ∈ spec B)
    (hRA : R ∈ spec A₁) : ∃ d ∈ B, d ≠ 0 ∧ R ∈ spec (away B d) ∧ spec (away B d) ⊆ spec A₁ := by
  obtain ⟨q, hq, rfl⟩ := id hRA
  obtain ⟨q', hq', e'⟩ := id hRB
  obtain ⟨s, hs, hBs⟩ := exists_le_away_of_fg_le_localizationAt hB hq (e' ▸ fun x hx => Algebra.subset_adjoin (Or.inl hx))
  obtain ⟨t, ht, hAt⟩ := exists_le_away_of_fg_le_localizationAt hA hq' (e' ▸ fun x hx => Algebra.subset_adjoin (Or.inl hx))
  have hsU := isUnitIn_localizationAt_of_not_mem hs
  have htU : IsUnitIn (localizationAt A₁ q) (t : K) := e' ▸ isUnitIn_localizationAt_of_not_mem ht
  have htB : (t : K) ∈ B := t.2
  have ht0 : (t : K) ≠ 0 := htU.2.1
  have hs0 : (s : K) ≠ 0 := hsU.2.1
  obtain ⟨N, hN⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff htB ht0).1 (hAt s.2)
  set d : K := (t : K) * ((t : K) ^ N * s) with hd
  have hdB : d ∈ B := mul_mem htB hN
  have hd0 : d ≠ 0 := mul_ne_zero ht0 (mul_ne_zero (pow_ne_zero _ ht0) hs0)
  have hdU : IsUnitIn (localizationAt A₁ q) d := isUnitIn_mul htU (isUnitIn_mul ⟨pow_mem htU.1 N, pow_ne_zero _ ht0,
    by rw [← inv_pow]; exact pow_mem htU.2.2 N⟩ hsU)
  refine ⟨d, hdB, hd0, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hdB hd0 hRB hdU, ?_⟩
  have hdi : d⁻¹ ∈ away B d := Algebra.subset_adjoin (Or.inr rfl)
  have hBd : ∀ x ∈ B, x ∈ away B d := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hti : (t : K)⁻¹ ∈ away B d := by
    have : (t : K)⁻¹ = ((t : K) ^ N * s) * d⁻¹ := by rw [hd]; field_simp
    rw [this]; exact mul_mem (hBd _ hN) hdi
  have hsi : (s : K)⁻¹ ∈ away B d := by
    have : (s : K)⁻¹ = (t : K) ^ (N + 1) * d⁻¹ := by rw [hd]; field_simp; ring
    rw [this]; exact mul_mem (pow_mem (hBd _ htB) _) hdi
  have hAd : A₁ ≤ away B d := by
    intro x hx
    have := hAt hx
    unfold away at this
    rw [← SetLike.mem_coe] at this ⊢
    revert this
    apply (show Algebra.adjoin Λ ((B : Set K) ∪ {(t : K)⁻¹}) ≤ away B d from
      Algebra.adjoin_le (Set.union_subset hBd (Set.singleton_subset_iff.2 hti)))
  have hsd : away A₁ (s : K) ≤ away B d :=
    Algebra.adjoin_le (Set.union_subset hAd (Set.singleton_subset_iff.2 hsi))
  intro R' hR'
  have h1 : R' ∈ spec (away A₁ (s : K)) :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.spec_adjoinInverse_subset_spec hdB hd0 hBs hsd hR'
  exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away s.2 hs0 h1).1

end
end ToricMonomialAlgebra

section
variable {Λ K₂ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂]

theorem fg_adjoin_range {n : ℕ} (f : Fin n → K₂) : (Algebra.adjoin Λ (Set.range f)).FG := by
  rw [← Set.Finite.coe_toFinset (Set.finite_range f)]
  exact Subalgebra.fg_adjoin_finset _
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
