import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.FacetFunctionalRadical
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem inv_laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : (laurentMonomial e a)⁻¹ = laurentMonomial e (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← MonomialNonUnits.laurentMonomial_add, add_neg_cancel, MonomialNonUnits.laurentMonomial_zero]

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [sub_eq_add_neg, MonomialNonUnits.laurentMonomial_add, ← inv_laurentMonomial, div_eq_mul_inv]

variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem isUnitIn_laurentMonomial_of_neg_mem (h : IsLogChart π A e Q y W a₀) {R : Subalgebra k K} (hR : R ∈ spec A) {a : Fin r → ℤ}
    (ha : a ∈ Q) (hna : -a ∈ Q) : IsUnitIn R (laurentMonomial e a) := by
  refine ⟨le_of_mem_spec hR (laurentMonomial_mem_of_isLogChart h ha), MonomialNonUnits.laurentMonomial_ne_zero e a, ?_⟩
  rw [inv_laurentMonomial]
  exact le_of_mem_spec hR (laurentMonomial_mem_of_isLogChart h hna)
end

structure LogChartData {k K : Type u} [Field k] [Field K] [Algebra k K] (V : BirationalSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K)
    (w : components V π η → ℚ) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (R : Subalgebra k K) where
  n : ℕ
  f : Fin n → Subalgebra k K
  φ : Fin n → ((Fin r → ℤ) →+ ℤ)
  wt : Fin n → ℚ
  mem : ∀ i, f i ∈ components V π R
  surj : ∀ ξ ∈ components V π R, ∃ i, f i = ξ
  ordE : ∀ i a, ord π (f i) (laurentMonomial e a) = φ i a
  wsumE : ∀ a ∈ Q, weightedOrder V π η w (laurentMonomial e a) = ∑ i, wt i * (φ i a : ℚ)
  wnn : ∀ i, 0 ≤ wt i
  wpos : ∀ i, 0 < wt i ↔ f i ∈ components V π η
  memQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ φ i a
  pointed : ∀ a ∈ Q, -a ∈ Q → a = 0
  inj : Function.Injective φ
  facet : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)
  two : 2 ≤ {i | 0 < wt i}.ncard
  face : ∃ b ∈ Q, ∀ i, φ i b = 0 ↔ 0 < wt i
  integ : ∀ a, ∃ z : ℤ, ∑ i, wt i * (φ i a : ℚ) = z

def LogChartData.ofCompsEq {k K : Type u} [Field k] [Field K] [Algebra k K] {V : BirationalSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K}
    {w : components V π η → ℚ} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {R R₂ : Subalgebra k K}
    (D : LogChartData V π η w e Q R) (h : components V π R₂ = components V π R) : LogChartData V π η w e Q R₂ :=
  { D with mem := fun i => h ▸ D.mem i, surj := fun ξ hξ => D.surj ξ (h ▸ hξ) }

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {η : Subalgebra k K}

theorem exists_isLogChart_at (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hGC : LogChartOnBasicOpen k)
    (hGS : IsGoodOver X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) :
    ∃ (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
      (W : Fin d → K) (a₀ : Fin r → ℤ), IsLogChart (pullback X π₀) A e Q y W a₀ ∧ spec A ⊆ V ∧ R ∈ spec A ∧
      (∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0) ∧
      (∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R ≤ ρ) := by
  have hVv := hGS.2.2.1
  have hFfin : {ρ | ρ ∈ strata V (pullback X π₀) ∧ ¬ R ≤ ρ}.Finite :=
    (hL.strata K X π₀ V hGS).subset fun ρ hρ => hρ.1
  have hUo := isOpenIn_setOf_forall_not_le hI hVar hVv _ hFfin fun ρ hρ =>
    ⟨hρ.1.1, fun h => hρ.2 (h ▸ le_top)⟩
  obtain ⟨A₁, hA₁, hRA₁, hA₁U⟩ := hUo.2 R ⟨hR, fun ρ hρ h => hρ.2 h⟩
  have hA₁V : spec A₁ ⊆ V := fun x hx => (hA₁U hx).1
  obtain ⟨S, hSfin, hSA, -, hS⟩ := isCoherentIdeal_pullback hI hGS A₁ hA₁ hA₁V
  set C := Classical.choice (hGS.2.2.2.2 R hR)
  obtain ⟨s, hsA, hsu, a₀, hch⟩ := hGC K (pullback X π₀) A₁ R hA₁ hRA₁ ⟨S, hSfin, hSA, hS⟩ C
  have hsp := (hB.away_chart hA₁ hsA hsu.2.1).2
  have hRA : R ∈ spec (localizationAway A₁ s) := by rw [hsp]; exact ⟨hRA₁, hsu⟩
  have hAsub : spec (localizationAway A₁ s) ⊆ spec A₁ := by rw [hsp]; exact fun x hx => hx.1
  refine ⟨localizationAway A₁ s, C.r, C.c, C.d, C.e, C.Q, C.y, C.W, a₀, hch, hAsub.trans hA₁V, hRA, ?_, ?_⟩
  · intro a ha hu
    by_contra h0
    exact (MonomialNonUnits.laurentMonomial_mem_nonUnitsIn_of_ne_zero C ha h0).2 hu
  · intro R₁ hR₁ ρ hρ hle
    by_contra hn
    exact (hA₁U (hAsub hR₁)).2 ρ ⟨hρ, hn⟩ hle

theorem ord_one_eq_zero_of_mem (hL : LocalToricProperties k) (hGS : IsGoodOver X π₀ V) {ξ : Subalgebra k K} (hξV : ξ ∈ V)
    (hξc : IsBoundaryComponent (pullback X π₀) ξ) : ord (pullback X π₀) ξ 1 = 0 :=
  (ord_eq_zero_iff_isUnitIn hL (isPoint_of_mem hGS.2.2.1 hξV) hξc (one_mem_monomials (pullback_subset_of_isGoodOver hGS _))).2 (LocalSubalgebras.isUnitIn_one ξ)

theorem eq_zero_of_isUnitIn_of_components_subset (hL : LocalToricProperties k) (hCC : ComponentsEqChartFacets k) (hGS : IsGoodOver X π₀ V) {A : Subalgebra k K}
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    {a₀ : Fin r → ℤ} (hch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R R₂ : Subalgebra k K}
    (hRA : R ∈ spec A) (hR₂A : R₂ ∈ spec A) (hpt : ∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0)
    (hc : components V (pullback X π₀) R ⊆ components V (pullback X π₀) R₂) :
    ∀ a ∈ Q, IsUnitIn R₂ (laurentMonomial e a) → a = 0 := by
  obtain ⟨h1, -, -, h4⟩ := hCC K X π₀ V A r c d e Q y W a₀ hGS hch hAV R hRA
  intro a ha hu
  have hneg : ∀ ξ ∈ components V (pullback X π₀) R, 0 ≤ ord (pullback X π₀) ξ (laurentMonomial e (-a)) := by
    intro ξ hξ
    obtain ⟨φ, -, -, hφ⟩ := h1 ξ hξ
    have hξ2 := hc hξ
    have hu' : IsUnitIn ξ (laurentMonomial e a) := LocalSubalgebras.IsUnitIn.mono hξ2.2.1 hu
    have h0 : ord (pullback X π₀) ξ (laurentMonomial e a) = 0 := by
      have := ord_unit_mul hL (isPoint_of_mem hGS.2.2.1 hξ.1) hξ.2.2 hu' 1
      rw [mul_one] at this
      rw [this, ord_one_eq_zero_of_mem hL hGS hξ.1 hξ.2.2]
    rw [hφ] at h0 ⊢
    rw [map_neg, h0, neg_zero]
  obtain ⟨a₁, ha₁, a₂, ha₂, hu₂, hdiff⟩ := h4 (-a) hneg
  have h20 := hpt a₂ ha₂ hu₂
  subst h20
  rw [sub_zero] at hdiff
  have hna : -a ∈ Q := hdiff ▸ ha₁
  exact hpt a ha (isUnitIn_laurentMonomial_of_neg_mem hch hRA ha hna)
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
