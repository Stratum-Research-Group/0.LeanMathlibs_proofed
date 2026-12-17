import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DenseBaseField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AmbientAlgebraicClosure
open Polynomial IntermediateField

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.StabilizerClosure

theorem stabilizer_of_ambientAlgebraicClosure {p : ℕ} [Fact p.Prime] (hA : ambientAlgebraicClosure.{u}) (hI : integralDegree.{u} p) : stabilizer.{u} p := by
  classical
  intro M _ _ _ K' F K1 hsph honto j e u s θ hExistsAdaptedBasis hG hs1 hsep hF hK1
  obtain ⟨Ω, iNF, iU, iC, iAC, ι, hι⟩ := hA M
  haveI : CharP Ω p := charP_of_injective_ringHom ι.injective p
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set K₀ := K'.map ι
  set sΩ : Fin e → Ω := fun i => ι (s i)
  let g : K' → K₀ := fun x => ⟨ι x, Subfield.mem_map.2 ⟨x, x.2, rfl⟩⟩
  have hsph0 : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K₀ := map_sphericallyComplete g
    (fun x y => by
      change dist (ι x) (ι y) = dist (x : M) y
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hι])
    (fun y => by
      obtain ⟨x, hx, hxy⟩ := Subfield.mem_map.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩) hsph
  have honto0 : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r := by
    intro r hr
    obtain ⟨x, hx, hxr⟩ := honto r hr
    exact ⟨ι x, Subfield.mem_map.2 ⟨x, hx, rfl⟩, by rw [hι, hxr]⟩
  set uΩ : Fin j → Ω := fun i => ι (u i)
  have hu : ∀ i, uΩ i ∈ K₀ := fun i => Subfield.mem_map.2 ⟨u i, (u i).2, rfl⟩
  have hu1 : ∀ i, ‖uΩ i‖ ≤ 1 := fun i => by
    rw [hι]; exact ((hExistsAdaptedBasis.2 0 (fun _ => ⟨0, hp0⟩)).2 i)
  have hsumι : ∀ a : (Fin j → Fin p) → K',
      ι ((∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p : K') : M) = ∑ I, (∏ m, uΩ m ^ (I m : ℕ)) * ι (a I) ^ p := by
    intro a
    have := map_sum (ι.comp K'.subtype) (fun I => (∏ m, u m ^ (I m : ℕ)) * a I ^ p) Finset.univ
    simp only [RingHom.coe_comp, Function.comp_apply, Subfield.coe_subtype, map_mul, map_pow,
      map_prod] at this
    rw [this]
  have hpb1 : ∀ x ∈ K₀, ∃ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) ∧
      x = ∑ I, (∏ i, uΩ i ^ (I i : ℕ)) * a I ^ p := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := Subfield.mem_map.1 hx
    obtain ⟨a, ha⟩ := hExistsAdaptedBasis.1 ⟨x₀, hx₀⟩
    refine ⟨fun I => ι (a I), fun I => Subfield.mem_map.2 ⟨a I, (a I).2, rfl⟩, ?_⟩
    rw [← hsumι, ← ha]
  have hpb2 : ∀ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) → ∀ J,
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ i, uΩ i ^ (I i : ℕ)) * a I ^ p‖ := by
    intro a ha J
    choose a₀ ha₀ hια using fun I => Subfield.mem_map.1 (ha I)
    have h := (hExistsAdaptedBasis.2 (fun I => ⟨a₀ I, ha₀ I⟩) J).1
    have e1 : a = fun I => ι (((⟨a₀ I, ha₀ I⟩ : K') : M)) := funext fun I => (hια I).symm
    rw [e1, ← hsumι, hι, hι]
    exact h
  have hGΩ : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I,
      ‖G.coeff I‖ ≤ ‖MvPolynomial.eval sΩ G‖ := by
    intro G hGK I
    obtain ⟨h1, h2⟩ := map_pullbackPolynomial ι K' G hGK
    rw [← h2, MvPolynomial.coeff_map, hι, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.StabilizerClosure.eval_map_algebraMap ι s, hι]
    exact hG _ h1 I
  have hs1Ω : ∀ i, ‖sΩ i‖ ≤ 1 := fun i => by simp only [sΩ]; rw [hι]; exact hs1 i
  have hsepΩ := isSeparable_map ι hsep
  obtain ⟨f, z, hz, hprop⟩ := isStable p hI hsph0 honto0 uΩ hu hu1 hpb1 hpb2 hGΩ hs1Ω hsepΩ
  set Kc := compositeField K₀ sΩ
  have hint : IsIntegral Kc (ι θ) := hsepΩ.isIntegral
  have hβ : ∀ i, ∃ x ∈ F, ‖z i - ι x‖ < 1 := fun i => dense_baseField ι hι hF hint (hz i).1 one_pos
  choose β hβF hβd using hβ
  set y : Fin f → Ω := fun i => ι (β i)
  have hyK : ∀ i, y i ∈ Kc⟮ι θ⟯ := fun i => intermediateField_subset ι hF (hβF i)
  have hyz : ∀ i, ‖y i - z i‖ < 1 := fun i => by rw [← norm_neg, neg_sub]; exact hβd i
  obtain ⟨hON, hSP⟩ := hprop y (fun i => ⟨hyK i, hyz i⟩)
  have hβ1 : ∀ i, ‖β i‖ ≤ 1 := fun i => by
    rw [← hι]
    have e1 : y i = (y i - z i) + z i := by ring
    calc ‖ι (β i)‖ = ‖y i‖ := rfl
      _ = ‖(y i - z i) + z i‖ := by rw [← e1]
      _ ≤ max ‖y i - z i‖ ‖z i‖ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.StabilizerClosure.norm_add_le _ _
      _ ≤ 1 := max_le (hyz i).le (hz i).2.le
  let ψK : K' →+* K₀ :=
    { toFun := g
      map_one' := Subtype.ext (by simp [g])
      map_mul' := fun a b => Subtype.ext (by simp [g])
      map_zero' := Subtype.ext (by simp [g])
      map_add' := fun a b => Subtype.ext (by simp [g]) }
  have haev : ∀ a : MvPolynomial (Fin e) K',
      MvPolynomial.aeval sΩ (MvPolynomial.map ψK a) = ι (MvPolynomial.aeval s a) := by
    intro a
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left]
    rfl
  refine ⟨f, β, hβF, fun i => ⟨?_, hβ1 i⟩, ?_, ?_⟩
  · show β i ∈ (K1 : Set M); rw [hK1]; exact subset_closure (hβF i)
  · intro a i I
    have h0 := hON (fun k => MvPolynomial.map ψK (a k)) i I
    rw [MvPolynomial.coeff_map] at h0
    simp only [haev] at h0
    have e2 : ∑ k, y k * ι (MvPolynomial.aeval s (a k)) =
        ι (∑ k, β k * MvPolynomial.aeval s (a k)) := by
      simp [y, map_sum, map_mul]
    rw [e2, hι] at h0
    have e3 : ‖((ψK ((a i).coeff I) : K₀) : Ω)‖ = ‖(((a i).coeff I : K') : M)‖ := hι _
    rw [e3] at h0
    exact h0
  · intro x hx ε hε
    have hx' : x ∈ closure (F : Set M) := by rw [← hK1]; exact hx
    obtain ⟨x', hx'F, hxx'⟩ := Metric.mem_closure_iff.1 hx' (ε / 2) (by positivity)
    obtain ⟨c, hc⟩ := hSP (ι x') (intermediateField_subset ι hF hx'F)
    have happ : ∀ i, ∃ e₀ ∈ K' ⊔ Subfield.closure (Set.range s), ‖((c i : Kc) : Ω) - ι e₀‖ < ε / 4 := by
      intro i
      obtain ⟨y0, hy0, hd⟩ := exists_approx_mem_topologicalClosure (c i).2 (by positivity : (0 : ℝ) < ε / 4)
      obtain ⟨e₀, he₀, rfl⟩ := baseField_subset ι hy0
      exact ⟨e₀, he₀, hd⟩
    choose ev hev hevd using happ
    obtain ⟨a, h, hh, hab⟩ := AdmissibleBasis.exists_common_denominator ev
      (fun i => AdmissibleBasis.le_fractionField hG hs1 (hev i))
    refine ⟨a, h, hh, ?_⟩
    have hsum : ∑ i, β i * MvPolynomial.aeval s (a i) / MvPolynomial.aeval s h = ∑ i, β i * ev i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hab i, mul_div_assoc]
    rw [hsum]
    have h2 : ‖x' - ∑ i, β i * ev i‖ ≤ ε / 4 := by
      rw [← hι, map_sub, hc, map_sum, ← Finset.sum_sub_distrib]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
      have e4 : ((c i : Kc) : Ω) * y i - ι (β i * ev i) = (((c i : Kc) : Ω) - ι (ev i)) * y i := by
        simp only [y, map_mul]; ring
      rw [e4, norm_mul]
      have hy1 : ‖y i‖ ≤ 1 := by simp only [y]; rw [hι]; exact hβ1 i
      calc ‖((c i : Kc) : Ω) - ι (ev i)‖ * ‖y i‖ ≤ ε / 4 * 1 :=
            mul_le_mul (hevd i).le hy1 (norm_nonneg _) (by positivity)
        _ = ε / 4 := mul_one _
    have h1 : ‖x - x'‖ < ε / 2 := by rw [← dist_eq_norm]; exact hxx'
    have e5 : x - ∑ i, β i * ev i = (x - x') + (x' - ∑ i, β i * ev i) := by ring
    rw [e5]
    exact lt_of_le_of_lt (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.StabilizerClosure.norm_add_le _ _) (max_lt (by linarith) (by linarith))

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
