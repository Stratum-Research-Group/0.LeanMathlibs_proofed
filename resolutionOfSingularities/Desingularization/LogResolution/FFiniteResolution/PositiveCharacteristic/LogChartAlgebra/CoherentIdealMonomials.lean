import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarIdealMonomial
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_self {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem isOpenIn_self {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) : IsOpenIn V V := by
  obtain ⟨⟨s, -, -, hs, hVeq⟩, -⟩ := hV
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hVeq] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, ?_⟩
  rw [hVeq]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA

theorem subset_of_isCoherentIdeal {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π₀) {R : Subalgebra k K}
    (hR : R ∈ X) : π₀ R ⊆ R := by
  obtain ⟨-, hop⟩ := isOpenIn_self hX
  obtain ⟨A, hA, hRA, hAX⟩ := hop R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  exact spanIn_subset_self (hSA.trans (le_of_mem_spec hRA))

theorem pullback_subset {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π₀) (R : Subalgebra k K) :
    pullback X π₀ R ⊆ R := by
  apply spanIn_subset_self
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (subset_of_isCoherentIdeal hX hπ hR₀ hf)

theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]; exact LocalSubalgebras.IsUnitIn.mul hx (LocalSubalgebras.IsUnitIn.inv hy)

section
variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem laurentMonomial_mem_of_isLogChart (h : IsLogChart π A e Q y W a₀) {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ A := by
  obtain ⟨-, -, -, -, ⟨-, hle, -⟩, -⟩ := h
  exact hle (Or.inl (Or.inl ⟨a, ha, rfl⟩))

theorem laurentMonomial_mem_monomials_of_isLogChart (h : IsLogChart π A e Q y W a₀) {R : Subalgebra k K} (hR : R ∈ spec A) (hπ : π R ⊆ R)
    {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ monomials π R := by
  have hAR := le_of_mem_spec hR
  have hc := h
  obtain ⟨-, -, -, -, -, -, -, hn, hrad⟩ := hc
  refine ⟨hAR (laurentMonomial_mem_of_isLogChart h ha), MonomialNonUnits.laurentMonomial_ne_zero e a, fun f hf => ?_⟩
  have hf' : f ∈ radicalIn R (π R) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad R hR] at hf'
  obtain ⟨hfR, n, hfn⟩ := hf'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hfn
  obtain ⟨m, hm⟩ := hn a ha
  have hb : laurentMonomial e (m • a₀ - a) ∈ R := hAR (laurentMonomial_mem_of_isLogChart h hm)
  have hsplit : laurentMonomial e (m • a₀) = laurentMonomial e a * laurentMonomial e (m • a₀ - a) := by
    rw [← MonomialNonUnits.laurentMonomial_add]; congr 1; abel
  refine ⟨hfR, n * m, ?_⟩
  refine Submodule.mem_span_singleton.mpr ⟨g ^ m * ⟨_, hb⟩, ?_⟩
  have hg' : (g : K) * laurentMonomial e a₀ = f ^ n := by
    rw [← hg]; rfl
  rw [pow_mul, ← hg']
  change ((g : K) ^ m * laurentMonomial e (m • a₀ - a)) * laurentMonomial e a = _
  rw [mul_pow, ← MonomialNonUnits.laurentMonomial_nsmul, hsplit]
  ring

theorem exists_mem_isUnitIn_div_laurentMonomial (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (h : IsLogChart π A e Q y W a₀) {R : Subalgebra k K}
    (hR : R ∈ spec A) {m : K} (hm : m ∈ monomials π R) : ∃ a ∈ Q, IsUnitIn R (m / laurentMonomial e a) := by
  have hpt : IsPoint R := ⟨A, h.1, hR⟩
  obtain ⟨C, φ, -, hCQ, -, hratio, -⟩ := hCG K π A r c d e Q y W a₀ h R hR
  obtain ⟨b, hb, hu⟩ := hMonomialDivisorEqUnitMulMonomial K π R hpt C m hm
  rw [hCQ] at hb
  obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.mp hb
  refine ⟨a, ha, ?_⟩
  have h1 := isUnitIn_div hu (hratio a)
  have hne1 : laurentMonomial C.e (φ a) ≠ 0 := MonomialNonUnits.laurentMonomial_ne_zero _ _
  have hne2 : laurentMonomial e a ≠ 0 := MonomialNonUnits.laurentMonomial_ne_zero _ _
  have : m / laurentMonomial C.e (φ a) / (laurentMonomial e a / laurentMonomial C.e (φ a)) = m / laurentMonomial e a := by
    field_simp
  rwa [this] at h1
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
