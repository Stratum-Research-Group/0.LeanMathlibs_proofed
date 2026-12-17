import Desingularization.SemistableReduction.LogChartAlgebra.StarIdealMonomial
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem isOpenIn_self {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) : Desingularization.LogRegularModels.IsOpenSubspace V V := by
  obtain ⟨⟨s, -, -, hs, hVeq⟩, -⟩ := hV
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hVeq] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, ?_⟩
  rw [hVeq]
  exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA

theorem apply_subset_of_isIdealSheaf {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀) {R : Subalgebra k K}
    (hR : R ∈ X) : π₀ R ⊆ R := by
  obtain ⟨-, hop⟩ := isOpenIn_self hX
  obtain ⟨A, hA, hRA, hAX⟩ := hop R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  exact spanIn_subset_of_subset (hSA.trans (le_of_mem_spec hRA))

theorem pullback_subset_of_isIdealSheaf {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀) (R : Subalgebra k K) :
    Desingularization.LogRegularModels.pullback X π₀ R ⊆ R := by
  apply spanIn_subset_of_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (apply_subset_of_isIdealSheaf hX hπ hR₀ hf)

theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]; exact Localizations.IsUnitIn.mul hx (Localizations.IsUnitIn.inv hy)

section
variable {π : Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem laurentMonomial_mem (h : IsEtaleLogChart π A e Q y W a₀) {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ A := by
  obtain ⟨-, -, -, -, ⟨hle, -⟩, -⟩ := h
  exact hle (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

theorem laurentMonomial_mem_monomials_of_isEtaleLogChart (h : IsEtaleLogChart π A e Q y W a₀) {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (hπ : π R ⊆ R)
    {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ Desingularization.LogRegularModels.monomials π R := by
  have hAR := le_of_mem_spec hR
  have hc := h
  obtain ⟨-, -, -, -, -, -, -, hn, hrad⟩ := hc
  refine ⟨hAR (laurentMonomial_mem h ha), ConeMonomials.laurentMonomial_ne_zero e a, fun f hf => ?_⟩
  have hf' : f ∈ Desingularization.LogRegularModels.radical R (π R) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad R hR] at hf'
  obtain ⟨hfR, n, hfn⟩ := hf'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hfn
  obtain ⟨m, hm⟩ := hn a ha
  have hb : laurentMonomial e (m • a₀ - a) ∈ R := hAR (laurentMonomial_mem h hm)
  have hsplit : laurentMonomial e (m • a₀) = laurentMonomial e a * laurentMonomial e (m • a₀ - a) := by
    rw [← ConeMonomials.laurentMonomial_add]; congr 1; abel
  refine ⟨hfR, n * m, ?_⟩
  refine Submodule.mem_span_singleton.mpr ⟨g ^ m * ⟨_, hb⟩, ?_⟩
  have hg' : (g : K) * laurentMonomial e a₀ = f ^ n := by
    rw [← hg]; rfl
  rw [pow_mul, ← hg']
  change ((g : K) ^ m * laurentMonomial e (m • a₀ - a)) * laurentMonomial e a = _
  rw [mul_pow, ← ConeMonomials.laurentMonomial_nsmul, hsplit]
  ring

theorem exists_isU_div_laurentMonomial (hCG : LogChartPointHasLogCoord k) (hMonomialDivUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k) (h : IsEtaleLogChart π A e Q y W a₀) {R : Subalgebra k K}
    (hR : R ∈ Desingularization.LogRegularModels.spec A) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) : ∃ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn R (m / laurentMonomial e a) := by
  have hpt : IsPoint R := ⟨A, h.1, hR⟩
  obtain ⟨C, φ, -, hCQ, -, hratio, -⟩ := hCG K π A r c d e Q y W a₀ h R hR
  obtain ⟨b, hb, hu⟩ := hMonomialDivUnitTimesMonomial K π R hpt C m hm
  rw [hCQ] at hb
  obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.mp hb
  refine ⟨a, ha, ?_⟩
  have h1 := isUnitIn_div hu (hratio a)
  have hne1 : laurentMonomial C.e (φ a) ≠ 0 := ConeMonomials.laurentMonomial_ne_zero _ _
  have hne2 : laurentMonomial e a ≠ 0 := ConeMonomials.laurentMonomial_ne_zero _ _
  have : m / laurentMonomial C.e (φ a) / (laurentMonomial e a / laurentMonomial C.e (φ a)) = m / laurentMonomial e a := by
    field_simp
  rwa [this] at h1
end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
