import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.InteriorMonomialRadical
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem exists_isUnitIn_away_and {A R : Subalgebra k K} {P Q : Subalgebra k K → Prop}
    (hP : ∀ B B' : Subalgebra k K, B ≤ B' → P B → P B') (hQ : ∀ B B' : Subalgebra k K, B ≤ B' → Q B → Q B')
    (h1 : ∃ b ∈ A, IsUnitIn R b ∧ P (away A b)) (h2 : ∃ b ∈ A, IsUnitIn R b ∧ Q (away A b)) :
    ∃ b ∈ A, IsUnitIn R b ∧ P (away A b) ∧ Q (away A b) := by
  obtain ⟨b, hb, hbR, hb'⟩ := h1
  obtain ⟨c, hc, hcR, hc'⟩ := h2
  have h0 : b * c ≠ 0 := mul_ne_zero hbR.2.1 hcR.2.1
  refine ⟨b * c, A.mul_mem hb hc, isUnitIn_mul hbR hcR, hP _ _ (away_le_away_mul hc h0) hb', hQ _ _ ?_ hc'⟩
  rw [mul_comm] at h0 ⊢
  exact away_le_away_mul hb h0

theorem exists_isUnitIn_away_imp {A R : Subalgebra k K} {c : Prop} {P : Subalgebra k K → Prop}
    (h : c → ∃ b ∈ A, IsUnitIn R b ∧ P (away A b)) : ∃ b ∈ A, IsUnitIn R b ∧ (c → P (away A b)) := by
  by_cases hc : c
  · obtain ⟨b, hb, hbR, hP⟩ := h hc
    exact ⟨b, hb, hbR, fun _ => hP⟩
  · exact ⟨1, A.one_mem, isUnitIn_one R, fun h' => absurd h' hc⟩

theorem exists_isUnitIn_pow_mem_spanIn_away {A R : Subalgebra k K} (hR : R ∈ spec A) {T : Set K} {x : K} (h : ∃ n : ℕ, x ^ n ∈ spanIn R T) :
    ∃ b ∈ A, IsUnitIn R b ∧ ∃ n : ℕ, x ^ n ∈ spanIn (away A b) T := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨b, hb, hbR, h'⟩ := exists_isUnitIn_mem_spanIn_away hR hn
  exact ⟨b, hb, hbR, n, h'⟩

theorem exists_pow_mem_spanIn_mono {T : Set K} {x : K} : ∀ B B' : Subalgebra k K, B ≤ B' →
    (∃ n : ℕ, x ^ n ∈ spanIn B T) → ∃ n : ℕ, x ^ n ∈ spanIn B' T :=
  fun _ _ h ⟨n, hn⟩ => ⟨n, spanIn_mono_subalgebra h hn⟩

theorem imp_mem_spanIn_mono {c : Prop} {T : Set K} {x : K} : ∀ B B' : Subalgebra k K, B ≤ B' →
    (c → x ∈ spanIn B T) → c → x ∈ spanIn B' T :=
  fun _ _ h h1 h2 => spanIn_mono_subalgebra h (h1 h2)

theorem exists_isUnitIn_away_of_radicalIn_eq {A R : Subalgebra k K} (hR : R ∈ spec A) {S₀ : Set K} (hS₀ : S₀.Finite) (hSA : S₀ ⊆ A)
    {g : K} (hg : g ∈ R) (c : Prop) (hrad : radicalIn R (spanIn R S₀) = radicalIn R {g})
    (hpr : c → spanIn R S₀ = spanIn R {g}) :
    ∃ u ∈ A, IsUnitIn R u ∧ g ∈ away A u ∧ (∃ n : ℕ, g ^ n ∈ spanIn (away A u) S₀) ∧ (c → g ∈ spanIn (away A u) S₀) ∧
      ∀ s ∈ S₀, (∃ n : ℕ, s ^ n ∈ spanIn (away A u) {g}) ∧ (c → s ∈ spanIn (away A u) {g}) := by
  classical
  have hSR : S₀ ⊆ R := fun x hx => ((chartAxioms_of_isNoetherianRing k).spec_iff.1 hR).2.1 (hSA hx)
  have hsR : spanIn R S₀ ⊆ R := spanIn_subset hSR
  have hs1 : ∀ s ∈ S₀, ∃ n : ℕ, s ^ n ∈ spanIn R {g} := fun s hs => by
    have : s ∈ radicalIn R {g} := hrad ▸ mem_radicalIn_of_mem hsR (Submodule.subset_span hs)
    exact ⟨this.2.choose, this.2.choose_spec⟩
  have hg1 : ∃ n : ℕ, g ^ n ∈ spanIn R S₀ := by
    have : g ∈ radicalIn R (spanIn R S₀) := hrad ▸ mem_radicalIn_of_mem (by simpa using hg) rfl
    obtain ⟨-, n, hn⟩ := this
    exact ⟨n, by rw [spanIn_spanIn] at hn; exact hn⟩
  let P : K → Subalgebra k K → Prop := fun s B => (∃ n : ℕ, s ^ n ∈ spanIn B {g}) ∧ (c → s ∈ spanIn B {g})
  have hPm : ∀ s, ∀ B B' : Subalgebra k K, B ≤ B' → P s B → P s B' := fun s B B' h hP =>
    ⟨exists_pow_mem_spanIn_mono B B' h hP.1, imp_mem_spanIn_mono B B' h hP.2⟩
  obtain ⟨u₁, hu₁, hu₁R, hP⟩ := exists_isUnitIn_forall_finset_away hS₀.toFinset P hPm (fun s hs => by
    rw [Set.Finite.mem_toFinset] at hs
    exact exists_isUnitIn_away_and (exists_pow_mem_spanIn_mono) (imp_mem_spanIn_mono) (exists_isUnitIn_pow_mem_spanIn_away hR (hs1 s hs))
      (exists_isUnitIn_away_imp (P := fun B => s ∈ spanIn B {g}) fun hc => exists_isUnitIn_mem_spanIn_away hR ((Set.ext_iff.1 (hpr hc) s).1 (Submodule.subset_span hs))))
  let Q : Subalgebra k K → Prop := fun B => g ∈ B ∧ (∃ n : ℕ, g ^ n ∈ spanIn B S₀) ∧ (c → g ∈ spanIn B S₀)
  have hQm : ∀ B B' : Subalgebra k K, B ≤ B' → Q B → Q B' := fun B B' h hQ =>
    ⟨h hQ.1, exists_pow_mem_spanIn_mono B B' h hQ.2.1, imp_mem_spanIn_mono B B' h hQ.2.2⟩
  have hQ : ∃ b ∈ A, IsUnitIn R b ∧ Q (away A b) := by
    obtain ⟨b, hb, hbR, h1, h2⟩ := exists_isUnitIn_away_and (P := fun B => g ∈ B)
      (Q := fun B => (∃ n : ℕ, g ^ n ∈ spanIn B S₀) ∧ (c → g ∈ spanIn B S₀))
      (fun B B' h h' => h h') (fun B B' h h' => ⟨exists_pow_mem_spanIn_mono B B' h h'.1, imp_mem_spanIn_mono B B' h h'.2⟩)
      (exists_isUnitIn_mem_away hR hg) (exists_isUnitIn_away_and exists_pow_mem_spanIn_mono imp_mem_spanIn_mono (exists_isUnitIn_pow_mem_spanIn_away hR hg1)
        (exists_isUnitIn_away_imp (P := fun B => g ∈ spanIn B S₀) fun hc => exists_isUnitIn_mem_spanIn_away hR ((Set.ext_iff.1 (hpr hc) g).2 (Submodule.subset_span rfl))))
    exact ⟨b, hb, hbR, h1, h2⟩
  obtain ⟨u, hu, huR, hQu, hPu⟩ := exists_isUnitIn_away_and (P := Q) (Q := fun B => ∀ s ∈ hS₀.toFinset, P s B) hQm
    (fun B B' h h' s hs => hPm s B B' h (h' s hs)) hQ ⟨u₁, hu₁, hu₁R, hP⟩
  exact ⟨u, hu, huR, hQu.1, hQu.2.1, hQu.2.2, fun s hs => hPu s (by rw [Set.Finite.mem_toFinset]; exact hs)⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
