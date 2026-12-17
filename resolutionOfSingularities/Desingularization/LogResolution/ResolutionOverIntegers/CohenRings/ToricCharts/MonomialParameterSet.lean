import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.DifferentialsOfUnitMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential

universe u

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def monomialParameterSet (R : Subalgebra Λ K) {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (y : Fin c → K) : Set R :=
  {x | (∃ q ∈ Q, (x : K) = unitMonomial e q) ∨ ∃ j, (x : K) = y j}

theorem span_D_quotient_eq_top_of_monomial (R : Subalgebra Λ K) {r c f : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (y : Fin c → K)
    (hyR : ∀ j, y j ∈ R) (I : Ideal R) (eα : R) (hJI : Ideal.span {eα} ≤ I)
    (hU : ∀ ω : Ω[(R ⧸ Ideal.span {eα})⁄ℤ], ω ∈ Submodule.span (R ⧸ Ideal.span {eα})
      (D ℤ (R ⧸ Ideal.span {eα}) '' (Ideal.Quotient.mk (Ideal.span {eα}) '' monomialParameterSet R Q e y)))
    (u : Fin f → Rˣ)
    (hQ0 : ∀ x : R, ∀ q ∈ Q, (x : K) = unitMonomial e q → x ∈ I ∨ ∃ n : Fin f → ℤ, x = ((∏ i, u i ^ n i : Rˣ) : R)) :
    Submodule.span (R ⧸ I) (Set.range fun j => D ℤ (R ⧸ I)
      (Fin.append (fun i => Ideal.Quotient.mk I (u i : R)) (fun j => Ideal.Quotient.mk I ⟨y j, hyR j⟩) j)) = ⊤ := by
  have h := span_D_map_eq_top_of_span_D_localization (Ideal.Quotient.factor hJI)
    (fun z => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk _ a, 1, by rw [map_one]; exact isUnit_one, by rw [map_one, mul_one]; rfl⟩)
    (Ideal.Quotient.mk (Ideal.span {eα}) '' monomialParameterSet R Q e y) (fun ω => ⟨1, by rw [map_one]; exact isUnit_one,
      by rw [one_smul]; exact hU ω⟩)
  rw [eq_top_iff]
  intro ω hω0
  clear hω0
  have hω := h.ge (Submodule.mem_top (x := ω))
  induction hω using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a b _ hb => exact Submodule.smul_mem _ a hb
  | mem z hz =>
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hz
  rw [Ideal.Quotient.factor_mk]
  rcases hx with ⟨q, hq, hxq⟩ | ⟨j, hj⟩
  · rcases hQ0 x q hq hxq with hI | ⟨n, hn⟩
    · rw [(Ideal.Quotient.eq_zero_iff_mem).2 hI, Derivation.map_zero]
      exact Submodule.zero_mem _
    · have hm : Ideal.Quotient.mk I x =
          ((∏ i, (Units.map (Ideal.Quotient.mk I : R →* R ⧸ I) (u i)) ^ n i : (R ⧸ I)ˣ) : R ⧸ I) := by
        have h5 : (Units.map (Ideal.Quotient.mk I : R →* R ⧸ I)) (∏ i, u i ^ n i) =
            ∏ i, (Units.map (Ideal.Quotient.mk I : R →* R ⧸ I) (u i)) ^ n i := by
          rw [map_prod]; simp only [map_zpow]
        rw [hn, ← h5, Units.coe_map]
        rfl
      rw [hm]
      refine Submodule.span_mono ?_ (D_prod_zpow_mem_span Finset.univ _ n)
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd c i, by simp only [Fin.append_left]; rfl⟩
  · have hx : x = ⟨y j, hyR j⟩ := Subtype.ext hj
    rw [hx]
    exact Submodule.subset_span ⟨Fin.natAdd f j, by simp only [Fin.append_right]; rfl⟩

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
