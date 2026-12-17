import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.PrimeSpanIn
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.FaceIdeals.Face
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isPrime_span_unitMonomial_not_mem_face {A : Subalgebra k K} {p : ℕ} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {R : Subalgebra k K} (hR : R ∈ spec A)
    (hexp : ∀ f ∈ R, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h ∧ f = ∑ q ∈ s, unitMonomial e q * h q)
    (hval : ∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → lam q = 0) →
      (∀ q ∈ Q, unitMonomial e q ∈ nonUnitsIn R → 0 < lam q) →
      ∃ v : K → WithTop ℤ, (∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
        (∀ f ∈ R, v f = ⊤ ↔ f = 0) ∧
        ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
          v (∑ q ∈ s, unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ)))
    (hd : ∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q, unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ Q, IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E)
    (hf : ∀ E, IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
      ((∑ q ∈ s, unitMonomial e q * h q) ∈ monomialSpanOfSet R e E ↔ ∀ q ∈ s, unitMonomial e q ∈ monomialSpanOfSet R e E))
    (F : AddSubmonoid (Fin r → ℤ)) (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F)
    (hunit : ∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → a ∈ F) :
    (Ideal.span {x : R | ∃ a ∈ Q, a ∉ F ∧ (x : K) = unitMonomial e a}).IsPrime := by
  classical
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ R := fun q hq => Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.FaceIdeals.unitMonomial_mem_of_mem_spec T hR hq
  have hFiff : ∀ a ∈ Q, ∀ b ∈ Q, (a + b ∈ (F : Set (Fin r → ℤ)) ↔
      a ∈ (F : Set (Fin r → ℤ)) ∧ b ∈ (F : Set (Fin r → ℤ))) := fun a ha b hb =>
    ⟨fun h => ⟨hface a ha b hb h, hface b hb a ha (by rwa [add_comm])⟩, fun h => F.add_mem h.1 h.2⟩
  obtain ⟨lF, hlF⟩ := exists_functional_exposing_face Q T.toric.1 (F : Set (Fin r → ℤ)) F.zero_mem hFiff
  have hUiff : ∀ a ∈ Q, ∀ b ∈ Q, (a + b ∈ {a | IsUnitIn R (unitMonomial e a)} ↔
      a ∈ {a | IsUnitIn R (unitMonomial e a)} ∧ b ∈ {a | IsUnitIn R (unitMonomial e a)}) := fun a ha b hb => by
    simp only [Set.mem_setOf_eq, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents.unitMonomial_add]; exact isUnitIn_mul_iff (hQR a ha) (hQR b hb)
  obtain ⟨mu, hmu⟩ := exists_functional_exposing_face Q T.toric.1 {a | IsUnitIn R (unitMonomial e a)}
    (by simp only [Set.mem_setOf_eq, unitMonomial_zero]; exact isUnitIn_one R) hUiff
  let E : Set (Fin r → ℤ) := {a | a ∈ Q ∧ a ∉ (F : Set (Fin r → ℤ))}
  have hEid : IsMonoidIdeal Q E :=
    ⟨fun a ha => ha.1, fun a ha b hb => ⟨Q.add_mem ha.1 hb, fun h => ha.2 (hface a ha.1 b hb h)⟩⟩
  have hout : ∀ q ∈ Q, unitMonomial e q ∈ monomialSpanOfSet R e E → q ∉ F := by
    intro q hq hqE hqF
    obtain ⟨b, hb, hbu, hqb⟩ := (hd E hEid q hq).1 hqE
    exact hqb.2 (F.add_mem hqF (hunit b hb hbu))
  let I : Ideal R := Ideal.span {x : R | ∃ a ∈ Q, a ∉ F ∧ (x : K) = unitMonomial e a}
  have hne0 : ∀ z : R, z ∉ I → (z : K) ≠ 0 := fun z hz h0 =>
    hz (by rw [show z = 0 from Subtype.ext h0]; exact I.zero_mem)
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h1
    have := mem_monomialSpanOfSet_of_mem_span (R := R) Q e (F : Set (Fin r → ℤ)) h1
    rw [show ((1 : R) : K) = unitMonomial e 0 by simp [unitMonomial_zero]] at this
    exact hout 0 Q.zero_mem this F.zero_mem
  · intro x y hxy
    by_contra hcon
    push Not at hcon
    obtain ⟨hx, hy⟩ := hcon
    have key : ∀ z : R, z ∉ I → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h ∧
        (z : K) = ∑ q ∈ s, unitMonomial e q * h q ∧ ∃ q ∈ s, q ∈ F := by
      intro z hz
      obtain ⟨s, h, hE, hzs⟩ := hexp z z.2 (hne0 z hz)
      refine ⟨s, h, hE, hzs, ?_⟩
      by_contra hno; push Not at hno
      exact hz (mem_span_of_eq_sum_unitMonomial_not_mem (F := (F : Set (Fin r → ℤ))) hQR s h hE.1 (fun q hq => (hE.2.2 q hq).1) hno hzs)
    obtain ⟨s₁, h₁, hE₁, hx₁, q₁, hq₁s, hq₁F⟩ := key x hx
    obtain ⟨s₂, h₂, hE₂, hy₂, q₂, hq₂s, hq₂F⟩ := key y hy
    have hq₁Q : q₁ ∈ Q := hE₁.1 hq₁s
    have hq₂Q : q₂ ∈ Q := hE₂.1 hq₂s
    let M : ℤ := mu q₁ + mu q₂ + 1
    let lam : (Fin r → ℤ) →+ ℤ := M • lF + mu
    have hlam : ∀ q, lam q = M * lF q + mu q := fun q => by simp [lam]
    have hM0 : 0 < M := by
      have := (hmu q₁ hq₁Q).1; have := (hmu q₂ hq₂Q).1; simp only [M]; omega
    obtain ⟨v, hvm, -, hvx⟩ := hval lam
      (fun q hq => by rw [hlam]; exact add_nonneg (mul_nonneg hM0.le (hlF q hq).1) (hmu q hq).1)
      (fun q hq hu => by rw [hlam, (hlF q hq).2.2 (hunit q hq hu), (hmu q hq).2.2 hu]; ring)
      (fun q hq hn => by
        rw [hlam]
        have h3 : mu q ≠ 0 := fun h0 => hn.2 ((hmu q hq).2.1 h0)
        have := mul_nonneg hM0.le (hlF q hq).1
        have := (hmu q hq).1
        omega)
    have hv1 : v (x : K) ≤ ((mu q₁ : ℤ) : WithTop ℤ) := by
      rw [hx₁, hvx s₁ h₁ hE₁]
      refine (Finset.inf_le hq₁s).trans ?_
      rw [hlam, (hlF q₁ hq₁Q).2.2 hq₁F]; simp
    have hv2 : v (y : K) ≤ ((mu q₂ : ℤ) : WithTop ℤ) := by
      rw [hy₂, hvx s₂ h₂ hE₂]
      refine (Finset.inf_le hq₂s).trans ?_
      rw [hlam, (hlF q₂ hq₂Q).2.2 hq₂F]; simp
    have hxy0 : ((x * y : R) : K) ≠ 0 := by
      rw [Subalgebra.coe_mul]; exact mul_ne_zero (hne0 x hx) (hne0 y hy)
    obtain ⟨s, h, hE, hs⟩ := hexp _ (x * y).2 hxy0
    have hmemE := mem_monomialSpanOfSet_of_mem_span (R := R) Q e (F : Set (Fin r → ℤ)) hxy
    rw [hs] at hmemE
    have hall := (hf E hEid s h hE).1 hmemE
    have hge : ((M : ℤ) : WithTop ℤ) ≤ v ((x * y : R) : K) := by
      rw [hs, hvx s h hE]
      refine Finset.le_inf fun q hq => ?_
      have hqQ := hE.1 hq
      have hqF := hout q hqQ (hall q hq)
      have h1 : lF q ≠ 0 := fun h0 => hqF ((hlF q hqQ).2.1 h0)
      have h2 := (hlF q hqQ).1
      have h3 := (hmu q hqQ).1
      have h1' : 1 ≤ lF q := by omega
      rw [hlam]; exact_mod_cast (show M ≤ M * lF q + mu q by nlinarith)
    have hprod : v ((x * y : R) : K) = v x + v y := by
      rw [Subalgebra.coe_mul]; exact (hvm x x.2 y y.2).1
    rw [hprod] at hge
    have h4 := hge.trans (add_le_add hv1 hv2)
    rw [← WithTop.coe_add] at h4
    have h5 := WithTop.coe_le_coe.1 h4
    simp only [M] at h5; omega

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.FaceIdeals.Face

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.FaceIdeals
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.BoundaryEquationPrimality Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood

theorem exists_facet_point {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    {A : Subalgebra Λ K} {p r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}
    (T : ToricAdicChart p A Q e α β) {R : Subalgebra Λ K} (hR : R ∈ spec A) (hCS : IsCentredShrunk R A Q e)
    (hexp : ∀ f ∈ R, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h ∧ f = ∑ q ∈ s, unitMonomial e q * h q)
    (hval : ∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → lam q = 0) →
      (∀ q ∈ Q, unitMonomial e q ∈ nonUnitsIn R → 0 < lam q) →
      ∃ v : K → WithTop ℤ, (∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
        (∀ f ∈ R, v f = ⊤ ↔ f = 0) ∧
        ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
          v (∑ q ∈ s, unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ)))
    (hd : ∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q, unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ Q, IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E)
    (hf : ∀ E, IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
      ((∑ q ∈ s, unitMonomial e q * h q) ∈ monomialSpanOfSet R e E ↔ ∀ q ∈ s, unitMonomial e q ∈ monomialSpanOfSet R e E))
    (φ : (Fin r → ℤ) →+ ℤ) (hφ : Desingularization.LogResolution.BirationalAlgebra.ToricFans.IsFacetFunctional (Q : Set (Fin r → ℤ)) φ) :
    ∃ η : Subalgebra Λ K, R ≤ η ∧ (∀ a ∈ Q, φ a = 0 → IsUnitIn η (unitMonomial e a)) ∧
      (∀ a ∈ Q, φ a ≠ 0 → ¬ IsUnitIn η (unitMonomial e a)) ∧
      (∀ R' ∈ spec A, (∀ q ∈ Q, φ q ≠ 0 → unitMonomial e q ∈ nonUnitsIn R') → R' ≤ η) ∧
      (∀ τ : K, (∀ a ∈ Q, φ a ≠ 0 → unitMonomial e a ∈ spanIn η {τ}) → ∀ y ∈ nonUnitsIn η, y ∈ spanIn η {τ}) := by
  set G := kernelFace Q φ with hGdef
  have hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ G → a ∈ G := by
    intro a ha b hb h
    have h0 := (mem_kernelFace.1 h).2
    rw [map_add] at h0
    have h1 := hφ.1 a ha
    have h2 := hφ.1 b hb
    exact ⟨ha, by omega⟩
  have hunit : ∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → a ∈ G := by
    intro a ha hU
    by_cases h0 : a = 0
    · rw [h0]; exact G.zero_mem
    · exact absurd hU (hCS.2.1 a ha h0).2
  have hP : (faceIdeal Q e G R).IsPrime :=
    Face.isPrime_span_unitMonomial_not_mem_face T hR hexp hval hd hf G hface hunit
  have hmemR : ∀ a ∈ Q, unitMonomial e a ∈ R := fun a ha => unitMonomial_mem_of_mem_spec T hR ha
  have hGQ : G ≤ Q := fun a ha => ha.1
  have hG : ∀ a (ha : a ∈ G), (⟨unitMonomial e a, hmemR a (hGQ ha)⟩ : R) ∉ faceIdeal Q e G R := by
    intro a haF hmem
    have ha : a ∈ Q := hGQ haF
    let E : Set (Fin r → ℤ) := {b | b ∈ Q ∧ b ∉ G}
    have hE : IsMonoidIdeal Q E := ⟨fun b hb => hb.1, fun b hb c hc =>
      ⟨Q.add_mem hb.1 hc, fun h => hb.2 (hface b hb.1 c hc h)⟩⟩
    have hin : unitMonomial e a ∈ monomialSpanOfSet R e E := by
      have h1 : ∀ y : R, (∃ b ∈ Q, b ∉ G ∧ (y : K) = unitMonomial e b) →
          (y : K) ∈ {f | ∃ q ∈ E, f = unitMonomial e q} := fun y ⟨b, hb, hbF, hy⟩ => ⟨b, ⟨hb, hbF⟩, hy⟩
      have hmem' : (⟨unitMonomial e a, hmemR a ha⟩ : R) ∈
          Ideal.span {y : R | (y : K) ∈ {f | ∃ q ∈ E, f = unitMonomial e q}} :=
        Ideal.span_mono (fun y hy => h1 y hy) hmem
      exact coe_mem_spanIn_of_mem_ideal_span hmem'
    obtain ⟨b, hb, hbU, hab⟩ := ((hd E hE a ha).1 hin)
    exact hab.2 (G.add_mem haF (hunit b hb hbU))
  have hAR : A ≤ R := (NormalAffineChart.mem_spec_iff.1 hR).2.1
  refine ⟨localizationAt R (faceIdeal Q e G R), le_localizationAt R _, fun a ha h0 => isUnitIn_localizationAt_faceIdeal hP hmemR hGQ hG ⟨ha, h0⟩,
    fun a ha h0 => not_isUnitIn_localizationAt_faceIdeal hP hmemR ha (fun h => h0 h.2), fun R' hR' hV => ?_,
    fun τ hgen y hy => nonUnitsIn_localizationAt_faceIdeal_subset_spanIn hP (fun a ha haG => hgen a ha (fun h0 => haG ⟨ha, h0⟩)) hy⟩
  obtain ⟨η', hη'A, hR'η', hRη', hV'⟩ := hCS.2.2 φ hφ.1 (hφ.2.1.elim fun a ha => ⟨a, ha.1, by rw [ha.2]; exact one_ne_zero⟩) R' hR' hV
  have hη'R : η' ∈ spec R := NormalAffineChart.mem_spec_iff.2 ⟨(NormalAffineChart.mem_spec_iff.1 hη'A).1, hRη', fun x hx => by
    obtain ⟨a, ha, b, hb, hub, hx'⟩ := (NormalAffineChart.mem_spec_iff.1 hη'A).2.2 x hx
    exact ⟨a, hAR ha, b, hAR hb, hub, hx'⟩⟩
  exact hR'η'.trans (le_localizationAt_faceIdeal hmemR hη'R (fun a ha haG => (hV' a ha (fun h0 => haG ⟨ha, h0⟩)).2))

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.FaceIdeals
