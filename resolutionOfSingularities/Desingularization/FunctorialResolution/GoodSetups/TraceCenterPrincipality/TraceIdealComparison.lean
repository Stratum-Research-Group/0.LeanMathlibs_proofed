import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.SquareRootCharts.Definitions
import Desingularization.FunctorialResolution.SquareRootCharts.PrincipalTraceCentres
import Desingularization.FunctorialResolution.SquareRootCharts.TraceIdeals
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.TraceIdealComparison
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.traceIdeal_eq_of_isDomain {B : Type u} [CommRing B] [IsDomain B] (J : Ideal B) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal J = _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J := rfl

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.traceProductCenter_eq_traceProductIdeal {A B : Type u} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] {r : ℕ}
    (IS : Ideal A) (ID : Fin r → Ideal A) (I : Ideal A) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceProductCenter (B := B) IS ID I = _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := B) IS ID I := rfl

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.map_localization_eq_top_of_not_le {B : Type u} [CommRing B] (J 𝔮 : Ideal B) [𝔮.IsPrime] (h : ¬ J ≤ 𝔮) :
    J.map (algebraMap B (Localization.AtPrime 𝔮)) = ⊤ := by
  obtain ⟨x, hx, hx𝔮⟩ := Set.not_subset.mp h
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx)
    (IsLocalization.map_units (Localization.AtPrime 𝔮) (⟨x, hx𝔮⟩ : 𝔮.primeCompl))

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.traceIdeal_not_le_of_map_eq_span {B : Type u} [CommRing B] [IsDomain B] (J : Ideal B) (hJ : J.FG) (𝔮 : Ideal B) [𝔮.IsPrime]
    {g : Localization.AtPrime 𝔮} (hg0 : g ≠ 0) (hg : J.map (algebraMap B (Localization.AtPrime 𝔮)) = Ideal.span {g}) :
    ¬ _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J ≤ 𝔮 := by
  classical
  have : IsDomain (Localization.AtPrime 𝔮) := IsLocalization.isDomain_of_atPrime _ 𝔮
  have hinj : Function.Injective (algebraMap B (Localization.AtPrime 𝔮)) :=
    IsLocalization.injective _ 𝔮.primeCompl_le_nonZeroDivisors
  obtain ⟨n, m, hm⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ
  have hspan : Ideal.span (algebraMap B (Localization.AtPrime 𝔮) '' J) = Ideal.span {g} := hg
  obtain ⟨_, ⟨a₀, ha₀, rfl⟩, u, hu, ha₀u⟩ := _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_mem_eq_mul_unit_of_mem_span hg0
    (S := algebraMap B (Localization.AtPrime 𝔮) '' J) (hspan ▸ Ideal.mem_span_singleton_self g)
    (fun s hs => Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span hs))
  have ha₀0 : a₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha₀u
    exact hg0 ((mul_eq_zero.mp ha₀u.symm).resolve_right hu.ne_zero)
  have hJa : J.map (algebraMap B (Localization.AtPrime 𝔮)) = Ideal.span {algebraMap B _ a₀} := by
    rw [hg, ha₀u, Ideal.span_singleton_mul_right_unit hu]
  have hgen : ∀ i, ∃ s : 𝔮.primeCompl, ∃ c : B, m i * s = a₀ * c := by
    intro i
    have hmem : algebraMap B (Localization.AtPrime 𝔮) (m i) ∈ Ideal.span {algebraMap B _ a₀} := by
      rw [← hJa]
      exact Ideal.mem_map_of_mem _ (hm ▸ Submodule.subset_span (Set.mem_range_self i))
    obtain ⟨ρ, hρ⟩ := Ideal.mem_span_singleton'.mp hmem
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl ρ
    refine ⟨s, c, hinj ?_⟩
    rw [map_mul, map_mul, ← hρ, ← hcs, mul_comm _ (algebraMap B _ a₀), mul_assoc, IsLocalization.mk'_spec]
  choose s c hsc using hgen
  set v : B := ∏ i, (s i : B) with hv
  have hv𝔮 : v ∈ 𝔮.primeCompl := Submonoid.prod_mem _ fun i _ => (s i).2
  have hvJ : ∀ b ∈ J, ∃ t, v * b = a₀ * t := by
    intro b hb
    rw [← hm] at hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨c i * ∏ j ∈ Finset.univ.erase i, (s j : B), ?_⟩
      rw [hv, ← Finset.mul_prod_erase Finset.univ (fun j => (s j : B)) (Finset.mem_univ i)]
      linear_combination (∏ j ∈ Finset.univ.erase i, (s j : B)) * hsc i
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨t₁, h₁⟩ := hx
      obtain ⟨t₂, h₂⟩ := hy
      exact ⟨t₁ + t₂, by rw [mul_add, h₁, h₂, mul_add]⟩
    | smul a x _ hx =>
      obtain ⟨t, ht⟩ := hx
      exact ⟨a * t, by rw [smul_eq_mul, mul_left_comm, ht]; ring⟩
  have hvtr : v ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J := _root_.Desingularization.FunctorialResolution.SquareRootCharts.mem_traceIdeal_of_mul_eq ha₀0 hvJ ha₀ rfl
  exact fun hle => hv𝔮 (hle hvtr)

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.exists_eq_mul_of_span_mul_eq_span {R : Type u} [CommRing R] [IsDomain R] {c t : R} (hc : c ≠ 0) (J : Ideal R)
    (h : Ideal.span {c} * J = Ideal.span {t}) : ∃ s, t = c * s ∧ J = Ideal.span {s} := by
  have ht : t ∈ Ideal.span {c} * J := h ▸ Ideal.mem_span_singleton_self t
  obtain ⟨s, hs, rfl⟩ := Ideal.mem_span_singleton_mul.mp ht
  refine ⟨s, rfl, le_antisymm (fun x hx => ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hs))⟩
  have hcx : c * x ∈ Ideal.span {c * s} := h ▸ Ideal.mem_span_singleton_mul.mpr ⟨x, hx, rfl⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hcx
  exact Ideal.mem_span_singleton'.mpr ⟨w, mul_left_cancel₀ hc (by rw [← hw]; ring)⟩

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.TraceIdealComparison
