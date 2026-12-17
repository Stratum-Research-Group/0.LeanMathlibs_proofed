import Desingularization.SemistableReduction.StableCharts.ExtensionMapAction
import Desingularization.HenselianFunctions.HenselianFunctionOverconvergence
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem act_eq_mul_unit_add_henselianFunction (hL : HasGaussPointsOverValuation k v F) (ℓ : HenselianPointAction k v F e) (hr : ∃ r : K, r ≠ 0 ∧ v r < 1) (g : K) :
    ∃ c : v.integer, v (c : K) = 1 ∧ ∃ ρg : ℝ≥0, ρg < 1 ∧ ∀ ν : v.integer, ρg < v (ν : K) →
      ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧ ∀ (R : Subring K) (_hR : R ≤ v.integer), (↑S : Set K) ⊆ R →
        ∃ f' : (MvPolynomial (Fin e) R →+* F) → F, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f' 0 ∧
          ∀ P : K →ₐ[k] F, IsPointOverValuation v P → ∀ σ : Fin e → F, (∀ l, ‖σ l‖ ≤ 1) →
            ℓ.act P σ g = P g * (P (c : K) + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun l => P (ν : K) * σ l)) := by
  classical
  have hR := Desingularization.HenselianFunctions.henselian_function_axioms.2.1 (MvPolynomial (Fin e) v.integer) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e)
  obtain ⟨c, hc, G, hG, hact⟩ : ∃ c : v.integer, v (c : K) = 1 ∧
      ∃ G : (MvPolynomial (Fin e) v.integer →+* F) → F, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) G (C c) ∧
        ∀ P s, IsPointOverValuation v P → (∀ i, ‖s i‖ ≤ 1) → ℓ.act P s g = P g * G (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) := by
    by_cases hg : g = 0
    · exact ⟨1, by simp, fun _ => 1, hR.2.2.2.1 _ _ _ (hR.1 (C 1)) fun π _ => by simp,
        fun P s _ _ => by simp [hg]⟩
    · exact ℓ.hf g hg
  obtain ⟨P₀, hP₀, s₀, hs₀⟩ := exists_isPointOverValuation_isGaussPoint (K := K) (k := k) (v := v) (F := F) (e := e) hL
  obtain ⟨f, hfdef⟩ : ∃ f : (MvPolynomial (Fin e) v.integer →+* F) → F, ∀ π, f π = G π + -π (C c) :=
    ⟨_, fun _ => rfl⟩
  have hneg := (hR.2.1 _ _ _ _ (hR.1 (C c)) (hR.1 (C c))).2.2
  have hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) f (C c + -C c) :=
    hR.2.2.2.1 _ _ _ (hR.2.1 _ _ _ _ hG hneg).1 fun π _ => hfdef π
  have hadm0 := Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint v v.integer le_rfl (restrictPoint P₀ v.integer) (fun r => hP₀ r) s₀ hs₀.1
  have hθ : ‖f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) s₀)‖₊ < 1 := by
    have := (hR.2.2.2.2.1 _ _ hf _ hadm0).1
    rw [add_neg_cancel, map_zero, sub_zero] at this
    exact_mod_cast this
  obtain ⟨ρg, hρg, hov⟩ := Desingularization.HenselianFunctions.henselianFunctionOverconvergence_of_closureProperties Desingularization.HenselianFunctions.henselian_function_axioms K v F e f ⟨_, hf⟩ (restrictPoint P₀ v.integer) s₀ _ 1
    (fun r => hP₀ r) hs₀ le_rfl (by simpa using hθ) hr
  refine ⟨c, hc, ρg, hρg, fun ν hν => ?_⟩
  obtain ⟨S, hS, hSR⟩ := hov ν hν
  refine ⟨S, hS, fun R hRV hSsub => ?_⟩
  obtain ⟨f', hf', hfe⟩ := hSR R hRV hSsub
  refine ⟨f', hf', fun P hP σ hσ => ?_⟩
  have h1 := hfe (restrictPoint P v.integer) σ (fun r => hP r) hσ
  rw [show (restrictPoint P v.integer).comp (Subring.inclusion hRV) = restrictPoint P R from RingHom.ext fun _ => rfl,
    map_one, one_mul] at h1
  have h2 : f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) σ) = G (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) σ) - P (c : K) := by
    rw [hfdef, sub_eq_add_neg]; simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
  rw [hact P σ hP hσ]
  calc P g * G (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) σ) = P g * (P (c : K) + f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) σ)) := by
        rw [h2]; ring
    _ = _ := by rw [h1]; rfl

end Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap

namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap

theorem existsExtensionOnDominatingChart : ExistsExtensionOnDominatingChart.{u} := by
  intro k K _ _ _ v F _ _ _ _ _ 𝒜 e ℓ hL hr i
  classical
  choose c hc ρg hρg hov using fun g : K => act_eq_mul_unit_add_henselianFunction (e := e) hL ℓ hr g
  obtain ⟨s₁, hs₁R, hs₁gen⟩ := 𝒜.gens i
  obtain ⟨S', hS'⟩ : ∃ S' : Finset K, S' = s₁ ∪ 𝒜.X i := ⟨_, rfl⟩
  have hS'R : ∀ g ∈ S', g ∈ 𝒜.R i := by
    intro g hg
    rw [hS'] at hg
    rcases Finset.mem_union.1 hg with h | h
    · exact hs₁R h
    · exact (𝒜.X_mem i g h).1
  refine ⟨S'.sup ρg, (Finset.sup_lt_iff (by simp)).2 fun g _ => hρg g, fun ν hρν hν1 => ?_⟩
  let ν' : v.integer := ⟨ν, hν1⟩
  have hgν : ∀ g ∈ S', ρg g < v (ν' : K) := fun g hg => lt_of_le_of_lt (Finset.le_sup hg) hρν
  choose S hS hSR using fun (g : K) (hg : g ∈ S') => hov g ν' (hgν g hg)
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hρν
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : Finset K, Ψ = ((S'.attach.biUnion fun g => S g.1 g.2) ∪
      S'.image (fun g => ((c g : v.integer) : K)) ∪ {ν}).erase 0 := ⟨_, rfl⟩
  obtain ⟨j₀, hij₀, hΨ⟩ := 𝒜.elu i Ψ (by rw [hΨdef]; exact Finset.notMem_erase 0 _)
  refine ⟨j₀, hij₀, fun j hj => ?_⟩
  have hj₀j : 𝒜.R j₀ ≤ 𝒜.R j := 𝒜.le_R j₀ j hj
  have hij : 𝒜.le i j := 𝒜.le_trans i j₀ j hij₀ hj
  have hin : ∀ x ∈ Ψ, v x ≤ 1 → x ∈ 𝒜.R j := fun x hx hv => hj₀j ((hΨ x hx).1 hv)
  have hνΨ : ν ∈ Ψ := by rw [hΨdef]; exact Finset.mem_erase.2 ⟨hν0, by simp⟩
  have hνj : ν ∈ 𝒜.R j := hin ν hνΨ hν1
  have hSj : ∀ g (hg : g ∈ S'), (↑(S g hg) : Set K) ⊆ 𝒜.R j := by
    intro g hg r hr
    by_cases hr0 : r = 0
    · rw [hr0]; exact (𝒜.R j).zero_mem
    · refine hin r ?_ (hS g hg r hr)
      rw [hΨdef]
      exact Finset.mem_erase.2 ⟨hr0, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, hr⟩))⟩
  have hcj : ∀ g ∈ S', ((c g : v.integer) : K) ∈ 𝒜.R j := by
    intro g hg
    have h0 : ((c g : v.integer) : K) ≠ 0 := by
      intro h; have := hc g; rw [h] at this; simp at this
    refine hin _ ?_ ((v.mem_integer_iff _).1 (c g).2)
    rw [hΨdef]
    exact Finset.mem_erase.2 ⟨h0, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hg))⟩
  have hnorm : ∀ π ∈ 𝒜.centredPoints F j, ‖π ⟨ν, hνj⟩‖₊ = v ν := by
    intro π hπ
    obtain ⟨u, hu, hv, a, hνa⟩ := (hΨ ν hνΨ).2
    have hν₀ : ν ∈ 𝒜.R j₀ := (hΨ ν hνΨ).1 hν1
    exact nnnorm_apply_eq_valuation_of_eq_unit_mul_monomial 𝒜 (comp_inclusion_mem_centredPoints 𝒜 hj hπ) hν₀ hu hv a hνa
  choose f' hf' hfe using fun (g : K) (hg : g ∈ S') => hSR g hg (𝒜.R j) (𝒜.R_le j) (hSj g hg)
  have hRj := henselianFunctionRingOps_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
  obtain ⟨z, hzdef⟩ : ∃ z : K → (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F, ∀ g (hg : g ∈ S') π,
      z g π = π (C ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩) * (π (C ⟨_, hcj g hg⟩) + f' g hg π) :=
    ⟨fun g π => if hg : g ∈ S' then
      π (C ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩) * (π (C ⟨_, hcj g hg⟩) + f' g hg π) else 0,
      fun g hg π => dif_pos hg⟩
  obtain ⟨r, hrdef⟩ : ∃ r : K → 𝒜.R j, ∀ g (hg : g ∈ S'),
      r g = ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩ * ⟨_, hcj g hg⟩ :=
    ⟨fun g => if hg : g ∈ S' then ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩ * ⟨_, hcj g hg⟩ else 0,
      fun g hg => dif_pos hg⟩
  have hz : ∀ g ∈ S', Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (z g) (C (r g)) := by
    intro g hg
    have h1 := hRj.1 (C ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩)
    have h2 := hRj.1 (C ⟨_, hcj g hg⟩)
    have h3 := (hRj.2.1 _ _ _ _ h2 (hf' g hg)).1
    have h4 := (hRj.2.1 _ _ _ _ h1 h3).2.1
    rw [add_zero, ← map_mul] at h4
    rw [hrdef g hg]
    exact hRj.2.2.2.1 _ _ _ h4 fun π _ => hzdef g hg π
  have hact : ∀ (P : K →ₐ[k] F) (σ : Fin e → F), IsPointOverValuation v P → (∀ l, ‖σ l‖ ≤ 1) → ∀ g ∈ S',
      z g (scaledPoint 𝒜 j ⟨ν, hνj⟩ P σ) = ℓ.act P σ g := by
    intro P σ hP hσ g hg
    rw [hzdef g hg, hfe g hg P hP σ hσ, scaledPoint_C, scaledPoint_C]
    rfl
  have hX : ∀ x ∈ 𝒜.X i, x ∈ S' ∧ ∀ π ∈ 𝒜.centredPoints F j, ∀ σ : Fin e → F, (∀ l, ‖σ l‖ ≤ 1) →
      ‖z x (Desingularization.HenselianFunctions.evalPoint π σ)‖₊ = v x := by
    intro x hx
    have hxS : x ∈ S' := by rw [hS']; exact Finset.mem_union_right _ hx
    refine ⟨hxS, fun π hπ σ hσ => ?_⟩
    have hadm := isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ σ hσ
    have hC : ∀ a, Desingularization.HenselianFunctions.evalPoint π σ (C a) = π a := fun a => by simp [Desingularization.HenselianFunctions.evalPoint]
    rw [hzdef x hxS, hC, hC, nnnorm_mul]
    obtain ⟨u, hu, hv, a, hxa⟩ := 𝒜.le_X i j hij x hx
    rw [nnnorm_apply_eq_valuation_of_eq_unit_mul_monomial 𝒜 hπ _ hu hv a hxa]
    have hc1 := norm_apply_eq_one_of_valuation_eq_one 𝒜 hπ (hcj x hxS) (hc x)
    have hf1 := (hRj.2.2.2.2.1 _ _ (hf' x hxS) _ hadm).1
    rw [map_zero, sub_zero] at hf1
    have : ‖π ⟨_, hcj x hxS⟩ + f' x hxS (Desingularization.HenselianFunctions.evalPoint π σ)‖ = 1 := by
      refine (norm_eq_of_norm_sub_lt ?_).trans hc1
      rw [add_sub_cancel_left, hc1]; exact hf1
    rw [nnnorm_eq_one_of_norm_eq_one this, mul_one]
  have hgen : ∀ f ∈ 𝒜.R i, ∃ p q : MvPolynomial S' k, v (aevalGenerators S' q) = 1 ∧ f * aevalGenerators S' q = aevalGenerators S' p := by
    intro f hf
    obtain ⟨a, ha, b, hb, hvb, hfab⟩ := hs₁gen f hf
    have hrange : Algebra.adjoin k (↑S' : Set K) = (aevalGenerators (k := k) S').range := by
      rw [aevalGenerators, ← Algebra.adjoin_range_eq_range_aeval]; congr 1; ext x; simp
    have hsub : Algebra.adjoin k (↑s₁ : Set K) ≤ Algebra.adjoin k (↑S' : Set K) :=
      Algebra.adjoin_mono (by rw [hS']; simp)
    have ha' := hsub ha
    have hb' := hsub hb
    rw [hrange] at ha' hb'
    obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 ha'
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 hb'
    have hb0 : b ≠ 0 := by intro h; rw [h] at hvb; simp at hvb
    refine ⟨p, q, by rw [hq]; exact hvb, ?_⟩
    rw [hp, hq, hfab, div_mul_cancel₀ _ hb0]
  let D : ExtensionData 𝒜 ℓ i j := ⟨⟨ν, hνj⟩, hν0, S', hS'R, hgen, z, r, hz, hact, hX⟩
  exact ⟨hνj, hnorm, extensionMap D hL, isActionExtension_extensionMap D hL⟩

end Desingularization.SemistableReduction.FormalFlows
