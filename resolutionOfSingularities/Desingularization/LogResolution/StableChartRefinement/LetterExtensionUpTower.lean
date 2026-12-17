import Desingularization.LogResolution.StableChartRefinement.ResidueMap
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.DoubleCoeffBounds
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem presentedFunctionOverconvergence : PresentedFunctionOverconvergence.{u} :=
  presentedFunctionOverconvergence_of_descendsToCharts fun K _ v γ hγ _ F _ _ _ _ e f hf => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence.hasOverconvergenceRescaling K v γ hγ F e f hf

theorem exists_unit_presentedFunction_act (hL : HasIsometricGaussPoints k v F) (ℓ : ParametrizedPointMap k v F e) (hr : ∃ r : K, r ≠ 0 ∧ v r < 1) (g : K) :
    ∃ c : v.integer, v (c : K) = 1 ∧ ∃ ρg : ℝ≥0, ρg < 1 ∧ ∀ ν : v.integer, ρg < v (ν : K) →
      ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧ ∀ (R : Subring K) (_hR : R ≤ v.integer), ℓ.gr.toSubring ≤ R → (↑S : Set K) ⊆ R →
        ∃ f' : (MvPolynomial (Fin e) R →+* F) → F, IsPresentedFunctionWithResidue (groundPolynomial ℓ.gr R e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f' 0 ∧
          ∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ σ : Fin e → F, (∀ l, ‖σ l‖ ≤ 1) →
            ℓ.act P σ g = P g * (P (c : K) + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun l => P (ν : K) * σ l)) := by
  classical
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 (MvPolynomial (Fin e) v.integer) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e)
  obtain ⟨c, hc, G, hG, hact⟩ : ∃ c : v.integer, v (c : K) = 1 ∧
      ∃ G : (MvPolynomial (Fin e) v.integer →+* F) → F, IsPresentedFunctionWithResidue (groundPolynomial ℓ.gr v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) G (C c) ∧
        ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → ℓ.act P s g = P g * G (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) := by
    by_cases hg : g = 0
    · exact ⟨1, by simp, fun _ => 1, hR.2.2.2.1 _ _ _ (hR.1 (C 1)) fun π _ => by simp,
        fun P s _ _ => by simp [hg]⟩
    · exact ℓ.hf g hg
  obtain ⟨P₀, hP₀, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (K := K) (k := k) (v := v) (F := F) (e := e) hL
  obtain ⟨f, hfdef⟩ : ∃ f : (MvPolynomial (Fin e) v.integer →+* F) → F, ∀ π, f π = G π + -π (C c) :=
    ⟨_, fun _ => rfl⟩
  have hneg := IsPresentedFunction.neg (IsPresentedFunction.const (F := F) (g := groundPolynomial ℓ.gr v.integer e) (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) (C c))
  have hf : IsPresentedFunctionWithResidue (groundPolynomial ℓ.gr v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) f (C c + -C c) :=
    hR.2.2.2.1 _ _ _ (hR.2.1 _ _ _ _ hG hneg).1 fun π _ => hfdef π
  have hadm0 := Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint v v.integer le_rfl (restrictPoint P₀ v.integer) (fun r => hP₀ r) s₀ hs₀.1
  have hθ : ‖f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) s₀)‖₊ < 1 := by
    have := (hR.2.2.2.2.1 _ _ hf _ hadm0).1
    rw [add_neg_cancel, map_zero, sub_zero] at this
    exact_mod_cast this
  obtain ⟨ρg, hρg, hov⟩ := presentedFunctionOverconvergence K v ℓ.gr (fun c hc h0 => by
      have h1 := ℓ.gr_ok.2 c hc
      have h2 := ℓ.gr_ok.2 _ (ℓ.gr.inv_mem hc)
      rw [map_inv₀] at h2
      exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 ((v.ne_zero_iff).2 h0))).1 h2)) F e f ⟨_, hf⟩ (restrictPoint P₀ v.integer) s₀ _ 1
    (fun r => hP₀ r) hs₀ le_rfl (by simpa using hθ) hr
  refine ⟨c, hc, ρg, hρg, fun ν hν => ?_⟩
  obtain ⟨S, hS, hSR⟩ := hov ν hν
  refine ⟨S, hS, fun R hRV hγR hSsub => ?_⟩
  obtain ⟨f', hf', hfe⟩ := hSR R hRV hγR hSsub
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

end Desingularization.LogResolution.PushedBall.PointExtension

namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.PushedBall.PointExtension

theorem letterExtendsUpTower : LetterExtendsUpTower.{u} := by
  intro k K _ _ _ v F _ _ _ _ _ 𝒜 e ℓ hℓ hL hr i
  classical
  choose c hc ρg hρg hov using fun g : K => exists_unit_presentedFunction_act (e := e) hL ℓ hr g
  obtain ⟨s₁, hs₁R, hs₁gen⟩ := 𝒜.gensG i
  obtain ⟨sγ, hsγ, htw⟩ := PBasis.exists_finset_determining_twisted_ringHom (F := F) 𝒜.gr_fgr
  obtain ⟨S', hS'⟩ : ∃ S' : Finset K, S' = (s₁ ∪ sγ) ∪ 𝒜.X i := ⟨_, rfl⟩
  have hS'R : ∀ g ∈ S', g ∈ 𝒜.R i := by
    intro g hg
    rw [hS'] at hg
    rcases Finset.mem_union.1 hg with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hs₁R h
      · exact 𝒜.gr_mem i g (hsγ g h)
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
    exact nnnorm_eq_valuation_of_eq_unit_mul_monomial 𝒜 (comp_inclusion_mem_centredPoints 𝒜 hj hπ) hν₀ hu hv a hνa
  choose f' hf' hfe using fun (g : K) (hg : g ∈ S') => hSR g hg (𝒜.R j) (𝒜.R_le j) (hℓ ▸ groundField_le_chartRing 𝒜 j) (hSj g hg)
  rw [hℓ] at hf'
  have hRj := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
  obtain ⟨z, hzdef⟩ : ∃ z : K → (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F, ∀ g (hg : g ∈ S') π,
      z g π = π (C ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩) * (π (C ⟨_, hcj g hg⟩) + f' g hg π) :=
    ⟨fun g π => if hg : g ∈ S' then
      π (C ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩) * (π (C ⟨_, hcj g hg⟩) + f' g hg π) else 0,
      fun g hg π => dif_pos hg⟩
  obtain ⟨r, hrdef⟩ : ∃ r : K → 𝒜.R j, ∀ g (hg : g ∈ S'),
      r g = ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩ * ⟨_, hcj g hg⟩ :=
    ⟨fun g => if hg : g ∈ S' then ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩ * ⟨_, hcj g hg⟩ else 0,
      fun g hg => dif_pos hg⟩
  have hz : ∀ g ∈ S', IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (z g) (C (r g)) := by
    intro g hg
    have h1 := IsPresentedFunction.const (F := F) (g := groundPolynomial 𝒜.gr (𝒜.R j) e) (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (C ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩)
    have h2 := IsPresentedFunction.const (F := F) (g := groundPolynomial 𝒜.gr (𝒜.R j) e) (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (C ⟨_, hcj g hg⟩)
    have h3 := (hRj.2.1 _ _ _ _ h2 (hf' g hg)).1
    have h4 := (hRj.2.1 _ _ _ _ h1 h3).2.1
    rw [add_zero, ← map_mul] at h4
    rw [hrdef g hg]
    exact hRj.2.2.2.1 _ _ _ h4 fun π _ => hzdef g hg π
  have hact : ∀ (P : K →ₐ[k] F) (σ : Fin e → F), IsIsometricPoint v P → (∀ l, ‖σ l‖ ≤ 1) → ∀ g ∈ S',
      z g (point 𝒜 j ⟨ν, hνj⟩ P σ) = ℓ.act P σ g := by
    intro P σ hP hσ g hg
    rw [hzdef g hg, hfe g hg P hP σ hσ, point_C, point_C]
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
    rw [nnnorm_eq_valuation_of_eq_unit_mul_monomial 𝒜 hπ _ hu hv a hxa]
    have hc1 := norm_eq_one_of_valuation_eq_one 𝒜 hπ (hcj x hxS) (hc x)
    have hf1 := (hRj.2.2.2.2.1 _ _ (hf' x hxS) _ hadm).1
    rw [map_zero, sub_zero] at hf1
    have : ‖π ⟨_, hcj x hxS⟩ + f' x hxS (Desingularization.HenselianFunctions.evalPoint π σ)‖ = 1 := by
      refine (norm_eq_of_norm_sub_lt ?_).trans hc1
      rw [add_sub_cancel_left, hc1]; exact hf1
    rw [nnnorm_eq_one_of_norm_eq_one this, mul_one]
  have hgen : ∀ f ∈ 𝒜.R i, ∃ p q : MvPolynomial S' 𝒜.gr, v (evalInField 𝒜 S' q) = 1 ∧ f * evalInField 𝒜 S' q = evalInField 𝒜 S' p := by
    intro f hf
    obtain ⟨a, ha, b, hb, hvb, hfab⟩ := hs₁gen f hf
    have hsub : Subring.closure ((𝒜.gr : Set K) ∪ ↑s₁) ≤ (evalInField 𝒜 S').range := by
      rw [Subring.closure_le]
      rintro x (hx | hx)
      · exact ⟨C ⟨x, hx⟩, by simp [evalInField]⟩
      · exact ⟨X ⟨x, by rw [hS']; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)⟩, by simp [evalInField]⟩
    obtain ⟨p, hp⟩ := hsub ha
    obtain ⟨q, hq⟩ := hsub hb
    have hb0 : b ≠ 0 := by intro h; rw [h] at hvb; simp at hvb
    refine ⟨p, q, by rw [hq]; exact hvb, ?_⟩
    rw [hp, hq, hfab, div_mul_cancel₀ _ hb0]
  have hγS : ∀ x ∈ sγ, x ∈ S' := fun x hx => by
    rw [hS']; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  let xj : K → 𝒜.R j := fun x => if hx : x ∈ 𝒜.R j then ⟨x, hx⟩ else 0
  have hxj : ∀ x (hx : x ∈ 𝒜.R j), xj x = ⟨x, hx⟩ := fun x hx => dif_pos hx
  obtain ⟨χ, hχ1, hχ2, hχ3⟩ := htw (𝒜.R j) (groundField_le_chartRing 𝒜 j) e (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
    (fun x π => z x π + -π (C (xj x))) (fun x hx => by
      have h1 := IsPresentedFunction.add (hz x (hγS x hx))
        (IsPresentedFunction.neg (IsPresentedFunction.const (g := groundPolynomial 𝒜.gr (𝒜.R j) e) (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (F := F) (C (xj x))))
      rw [← map_neg, ← map_add] at h1
      obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
      have h2 := valuation_lt_one_of_norm_lt_one j ⟨ν, hνj⟩ h1 hP hs₀.1 (by
        obtain ⟨θ, hθ, h⟩ := ℓ.lnk P s₀ hP hs₀.1
        beta_reduce
        rw [hact P s₀ hP hs₀.1 x (hγS x hx), point_C, hxj x (𝒜.gr_mem j x (hsγ x hx)), ← sub_eq_add_neg]
        exact (h x (hℓ ▸ hsγ x hx)).trans_lt hθ)
      exact IsPresentedFunction.of_sub_mem h1 (by rw [sub_zero]; exact Ideal.subset_span ⟨_, h2, rfl⟩))
  have hχa : ∀ (P : K →ₐ[k] F) (σ : Fin e → F), IsIsometricPoint v P → (∀ l, ‖σ l‖ ≤ 1) → ∀ c : 𝒜.gr,
      χ (point 𝒜 j ⟨ν, hνj⟩ P σ) c = ℓ.act P σ c := by
    intro P σ hP hσ c
    obtain ⟨θ, hθ, h⟩ := ℓ.lnk P σ hP hσ
    rw [hχ3 _ (isAdmissible_point j ⟨ν, hνj⟩ hP hσ) ((ℓ.act P σ : K →+* F).comp 𝒜.gr.subtype)
      ⟨θ, hθ, fun c => by rw [point_C]; exact h c (by rw [hℓ]; exact c.2)⟩ (fun c hc => by
        beta_reduce
        rw [hact P σ hP hσ c (hγS c hc), hxj c (𝒜.gr_mem j c c.2)]
        simp)]
    rfl
  let D : ExtensionData 𝒜 ℓ i j := ⟨⟨ν, hνj⟩, hν0, S', hS'R, hgen, z, r, hz, hact, hX, χ, hχ1, hχ2, hχa⟩
  exact ⟨hνj, hnorm, transferMap D hL, isLetterExtension_transferMap D hL⟩

end Desingularization.LogResolution.PushedBall
