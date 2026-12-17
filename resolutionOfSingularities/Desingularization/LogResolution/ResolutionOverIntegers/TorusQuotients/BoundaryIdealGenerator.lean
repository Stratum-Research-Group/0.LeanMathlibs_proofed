import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormEqualityUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

theorem mem_of_pow_mem_of_isNormal {k L : Type u} [CommRing k] [Field L] [Algebra k L] {R : Subalgebra k L} (hN : IsNormal R)
    {x : L} {d : ℕ} (hd : 0 < d) (h : x ^ d ∈ R) : x ∈ R := by
  apply hN
  refine ⟨Polynomial.X ^ d - Polynomial.C (⟨x ^ d, h⟩ : R),
    Polynomial.monic_X_pow_sub_C _ (Nat.pos_iff_ne_zero.1 hd), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  show x ^ d - x ^ d = 0
  exact sub_self _

theorem pow_mul_mul_inv_eq_of_mul_eq {F : Type*} [Field F] {m₁ m₂ g ε Nm Np T : F} (r d a : ℕ) (h1 : m₁ ≠ 0) (h2 : m₂ ≠ 0) (hε : ε ≠ 0)
    (hT : T ≠ 0) (hNm : Nm ≠ 0) (h : m₁ ^ d * Nm = ε * (m₂ ^ d * g ^ a * Np)) :
    g ^ a * Np * (T ^ (r * d) * Nm)⁻¹ = ε⁻¹ * ((m₂ / m₁ * T ^ r)⁻¹) ^ d := by
  have e : g ^ a * Np = m₁ ^ d * Nm / (ε * m₂ ^ d) := by
    rw [h]; field_simp
  rw [e, inv_pow, mul_pow, div_pow, ← pow_mul]
  field_simp

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem exists_dominated_center_boundaryIdeal_generator (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hIc : IntegralClosureProperties k) [FaithfulSMul k K] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ}
    (X' : FrameOverBase F₀ l K') (a : ℕ) (M : IdealSheaf k K) (hprin : ∀ R ∈ X'.F.X, IsPrincipalAt X'.F.π R)
    (hMe : ∀ R' ∈ X'.F.X, ∀ R ∈ F₀.X, Dominates (comapBase R') R → idealIntegralClosure R (M R) = idealIntegralClosure R (idealPow F₀.π a R))
    {Q : Subalgebra k K'} (hQX : Q ∈ X'.F.X) {P : Subalgebra k K} (hPX : spec P ⊆ F₀.X)
    (hPQ : P ≤ comapBase (K := K) Q) :
    ∃ R₀ ∈ spec P, Dominates (comapBase (K := K) Q) R₀ ∧ ∃ g : K', g ∈ Q ∧ g ≠ 0 ∧ X'.F.π Q = spanIn Q {g} ∧
      (∀ f ∈ M R₀, algebraMap K K' f ∈ spanIn Q {g ^ a}) ∧ g ^ a ∈ idealIntegralClosure Q (algebraMap K K' '' M R₀) := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (K := K)
  obtain ⟨hQl, hQn, -⟩ := hB.pt (by obtain ⟨A, hA, hQA, -⟩ := hV.pt X'.F.var hQX; exact ⟨A, hA, hQA⟩)
  obtain ⟨R₀, ⟨hR₀P, hd₀⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase (K := K) hQl) hPQ
  have hR₀X := hPX hR₀P
  refine ⟨R₀, hR₀P, hd₀, ?_⟩
  obtain ⟨g, hg⟩ := hprin Q hQX
  have hπQ : X'.F.π Q ⊆ Q := by
    intro x hx
    obtain ⟨A, hA, hQA, hAX⟩ := hV.pt X'.F.var hQX
    obtain ⟨S, -, hSA, -, hS⟩ := X'.F.idl A hA hAX
    rw [hS Q hQA] at hx
    exact NormalizedBlowupProperties.mul_mem_of_mem_spanIn (c := 1) le_rfl (fun y hy => by rw [mul_one]; exact NormalizedBlowupProperties.le_of_mem_spec hQA (hSA hy))
      hx |> fun h => by rwa [mul_one] at h
  have hgQ : g ∈ Q := hπQ (by rw [hg]; exact Submodule.subset_span rfl)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨A, hA, hQA, hAX⟩ := hV.pt X'.F.var hQX
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := X'.F.idl A hA hAX
    have : f ∈ X'.F.π Q := by rw [hS Q hQA]; exact Submodule.subset_span hfS
    rw [hg] at this
    obtain ⟨c, -, hc⟩ := mem_spanIn_singleton.1 this
    exact hf0 (by rw [hc, mul_zero])
  have hle : ∀ c ∈ R₀, algebraMap K K' c ∈ Q := fun c hc => hd₀.1 hc
  have huniq : ∀ R ∈ F₀.X, Dominates (comapBase (K := K) Q) R → R = R₀ := fun R hR hd =>
    hV.dom_eq F₀.var hR hR₀X (CubeExtension.isLocalSubalgebra_comapBase (K := K) hQl) hd hd₀
  have hpiQ := X'.piEq Q hQX
  have hC2a : ∀ s ∈ F₀.π R₀, algebraMap K K' s ∈ spanIn Q {g} := by
    intro s hs
    rw [← hg, hpiQ]
    exact Submodule.subset_span ⟨s, ⟨R₀, hR₀X, hd₀, hs⟩, rfl⟩
  have hC2b : g ∈ spanIn Q (algebraMap K K' '' F₀.π R₀) := by
    have : g ∈ X'.F.π Q := by rw [hg]; exact Submodule.subset_span rfl
    rw [hpiQ] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨s, ⟨R, hR, hd, hs⟩, rfl⟩
    rw [huniq R hR hd] at hs
    exact ⟨s, hs, rfl⟩
  have hMi := hMe Q hQX R₀ hR₀X hd₀
  have hpow : ∀ x ∈ idealPow F₀.π a R₀, algebraMap K K' x ∈ spanIn Q {g ^ a} := fun x hx =>
    algebraMap_mem_spanIn_pow_of_mem_span_pow hle hC2a a hx
  refine ⟨g, hgQ, hg0, hg, fun f hf => ?_, ?_⟩
  · have hf1 : f ∈ idealIntegralClosure R₀ (M R₀) := (hIc.span (R := R₀) (I := M R₀)).2.2.1 (Submodule.subset_span hf)
    rw [hMi] at hf1
    have hf2 := map_mem_idealIntegralClosure hIc hle hf1
    have hsub : algebraMap K K' '' idealPow F₀.π a R₀ ⊆ idealIntegralClosure Q {g ^ a} := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hIc.princ hQn]; exact hpow x hx
    have hf3 := hIc.mono le_rfl hsub hf2
    rwa [hIc.princ hQn] at hf3
  · have h1 : g ^ a ∈ spanIn Q (algebraMap K K' '' idealPow F₀.π a R₀) := pow_mem_spanIn_image_span_pow hC2b a
    have h2 : g ^ a ∈ idealIntegralClosure Q (algebraMap K K' '' idealPow F₀.π a R₀) := (hIc.span).2.2.1 h1
    refine hIc.mono le_rfl ?_ h2
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : x ∈ idealIntegralClosure R₀ (idealPow F₀.π a R₀) := (hIc.span (R := R₀)).2.2.1 (Submodule.subset_span hx)
    rw [← hMi] at hx1
    exact map_mem_idealIntegralClosure hIc hle hx1
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
