import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.PrimeSaturation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential

universe u

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem mem_spanIn_of_le {A R : Subalgebra Λ K} (h : A ≤ R) (S : Set K) {x : K} (hx : x ∈ spanIn A S) :
    x ∈ spanIn R S := by
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a z _ hz =>
    have : a • z = (⟨(a : K), h a.2⟩ : R) • z := rfl
    rw [this]; exact Submodule.smul_mem _ _ hz

theorem kaehlerMap_mem_span_D_image {B0 B1 : Type*} [CommRing B0] [CommRing B1] (φ : B0 →+* B1) (T0 : Set B0) (ω : Ω[B0⁄ℤ])
    (hω : ω ∈ Submodule.span B0 (D ℤ B0 '' T0)) :
    (letI := φ.toAlgebra; KaehlerDifferential.map ℤ ℤ B0 B1 ω) ∈ Submodule.span B1 (D ℤ B1 '' (φ '' T0)) := by
  letI := φ.toAlgebra
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    rw [KaehlerDifferential.map_D]
    exact Submodule.subset_span ⟨φ z, ⟨z, hz, rfl⟩, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [LinearMap.map_smul, ← algebraMap_smul B1 c]
    exact Submodule.smul_mem _ _ ha

theorem kaehler_mem_span_D_of_smul_mem_of_le_localization (A B : Subalgebra Λ K) (hAB : A ≤ B) (a : A) {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (e : Fin r → Kˣ) (y : Fin c → K)
    (hloc : ∀ z : B, ∃ x s : A, IsUnit (Subalgebra.inclusion hAB s) ∧ z * Subalgebra.inclusion hAB s = Subalgebra.inclusion hAB x)
    (g : A) (hg : IsUnit (Subalgebra.inclusion hAB g))
    (hU : ∀ ω : Ω[(A ⧸ Ideal.span {a})⁄ℤ], Ideal.Quotient.mk (Ideal.span {a}) g • ω ∈ Submodule.span (A ⧸ Ideal.span {a})
      (D ℤ (A ⧸ Ideal.span {a}) '' (Ideal.Quotient.mk (Ideal.span {a}) '' monomialParameterSet A Q e y))) :
    ∀ ω : Ω[(B ⧸ Ideal.span {Subalgebra.inclusion hAB a})⁄ℤ], ω ∈ Submodule.span (B ⧸ Ideal.span {Subalgebra.inclusion hAB a})
      (D ℤ (B ⧸ Ideal.span {Subalgebra.inclusion hAB a}) ''
        (Ideal.Quotient.mk (Ideal.span {Subalgebra.inclusion hAB a}) '' monomialParameterSet B Q e y)) := by
  let ι : A →+* B := (Subalgebra.inclusion hAB).toRingHom
  have hle : Ideal.span {a} ≤ (Ideal.span {ι a}).comap ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span rfl
  let φ : A ⧸ Ideal.span {a} →+* B ⧸ Ideal.span {ι a} := Ideal.quotientMap _ ι hle
  have hφmk : ∀ x : A, φ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (ι x) := fun x => rfl
  have h := span_D_map_eq_top_of_span_D_localization φ
    (fun z => by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨x, s, hs, hws⟩ := hloc w
      refine ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ s, ?_, ?_⟩
      · rw [hφmk]; exact hs.map _
      · rw [hφmk, hφmk, ← map_mul]; exact congrArg _ hws)
    (Ideal.Quotient.mk _ '' monomialParameterSet A Q e y)
    (fun ω => ⟨Ideal.Quotient.mk _ g, by rw [hφmk]; exact hg.map _, hU ω⟩)
  intro ω
  have hω := h.ge (Submodule.mem_top (x := ω))
  induction hω using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a b _ hb => exact Submodule.smul_mem _ a hb
  | mem z hz =>
    obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hz
    refine Submodule.subset_span ⟨_, ⟨ι x, ?_, rfl⟩, rfl⟩
    rcases hx with ⟨q, hq, hxq⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨q, hq, hxq⟩
    · exact Or.inr ⟨j, hj⟩

theorem kaehler_mem_span_D_of_subalgebra_eq {A₂ A₃ : Subalgebra Λ K} (h : A₂ = A₃) {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ)
    (α : Fin r → ℤ) (hα : α ∈ Q) (y : Fin c → K) (hQ2 : ∀ q ∈ Q, unitMonomial e q ∈ A₂) (hy2 : ∀ i, y i ∈ A₂)
    (hU2 : ∀ ω : Ω[(A₂ ⧸ Ideal.span {(⟨unitMonomial e α, hQ2 α hα⟩ : A₂)})⁄ℤ],
      ω ∈ Submodule.span (A₂ ⧸ Ideal.span {(⟨unitMonomial e α, hQ2 α hα⟩ : A₂)})
        (D ℤ (A₂ ⧸ Ideal.span {(⟨unitMonomial e α, hQ2 α hα⟩ : A₂)}) ''
          (Ideal.Quotient.mk (Ideal.span {(⟨unitMonomial e α, hQ2 α hα⟩ : A₂)}) '' monomialParameterSet A₂ Q e y))) :
    ∃ (hQ3 : ∀ q ∈ Q, unitMonomial e q ∈ A₃) (_ : ∀ i, y i ∈ A₃),
      ∀ ω : Ω[(A₃ ⧸ Ideal.span {(⟨unitMonomial e α, hQ3 α hα⟩ : A₃)})⁄ℤ],
        ω ∈ Submodule.span (A₃ ⧸ Ideal.span {(⟨unitMonomial e α, hQ3 α hα⟩ : A₃)})
          (D ℤ (A₃ ⧸ Ideal.span {(⟨unitMonomial e α, hQ3 α hα⟩ : A₃)}) ''
            (Ideal.Quotient.mk (Ideal.span {(⟨unitMonomial e α, hQ3 α hα⟩ : A₃)}) '' monomialParameterSet A₃ Q e y)) := by
  subst h
  exact ⟨hQ2, hy2, hU2⟩

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
