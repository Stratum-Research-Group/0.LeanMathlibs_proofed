import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CloseLiftOfGroundField
open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

variable (p : ℕ) [Fact p.Prime]

lemma natCast_eq_zero_of_valuation_lt_one {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (n : ℕ) (h : w (n : Ω) < 1) :
    (n : Ω) = 0 := by
  have hp2 := (Fact.out : p.Prime).two_le
  by_contra hne
  have hF : (n : Ω) ^ p = n := by
    have h2 := congrArg (ZMod.castHom (dvd_refl p) Ω) (ZMod.pow_card (n : ZMod p))
    rw [map_pow, map_natCast] at h2
    exact h2
  have h1 : (n : Ω) ^ (p - 1) = 1 := by
    have hp1 : p = (p - 1) + 1 := by omega
    have : (n : Ω) ^ (p - 1) * n = 1 * n := by rw [← pow_succ, ← hp1, hF, one_mul]
    exact mul_right_cancel₀ hne this
  have h3 := congrArg w h1
  rw [map_pow, map_one] at h3
  have hlt : w (n : Ω) ^ (p - 1) < 1 := pow_lt_one₀ (zero_le) h (by omega)
  rw [h3] at hlt; exact lt_irrefl _ hlt

lemma charP_quotient_span_adicParameter {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} {B : Subalgebra κ Ω}
    (hB : ∀ f ∈ B, w f ≤ 1) {ζ : Ω} (hζ : ζ ∈ B) (hζ1 : w ζ < 1) :
    CharP (adicSeriesSubring w B hB ζ hζ ⧸ Ideal.span {adicParameter w B hB hζ}) p := by
  refine CharP.quotient' p _ (fun x hx => ?_)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hx
  have h2 : (c : Ω) * ζ = (x : Ω) := by have := congrArg Subtype.val hc; simpa [adicParameter] using this
  apply Subtype.ext
  simp only [SubringClass.coe_natCast, ZeroMemClass.coe_zero]
  apply natCast_eq_zero_of_valuation_lt_one p w
  rw [← h2, map_mul]
  calc w (c : Ω) * w ζ ≤ 1 * w ζ := mul_le_mul_of_nonneg_right (valuation_le_one_of_mem_adicSeriesSet w c.2) (zero_le)
    _ < 1 := by rw [one_mul]; exact hζ1

theorem existsCloseLiftOfGroundField : ExistsCloseLiftOfGroundField.{u} p := by
  intro Ω _ _ _ w hc κ₁ L₁ κ₂ L₂ hC N τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ A₁ A₂ hA₁ hA₂ hτ1
    hτ2 hDA ζ hζ hζ0 hζ1 δ hδ
  classical
  obtain ⟨⟨e, s, hs⟩, -⟩ := PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p κ₁ hC.1.1.1
  have hcl : InValuationClosure w (L₁ : Set Ω) (L₂ : Set Ω) := hC.1.1.2.2.2.2.1
  set δ₀ : ℝ≥0 := min δ (1 / 2) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀1 : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have happ : ∀ i, ∃ z ∈ (L₂ : Set Ω), w ((s i : Ω) - z) < δ₀ := fun i =>
    hcl (s i : Ω) (L₁.algebraMap_mem (s i)) δ₀ hδ₀0
  choose sS hsL hsw using happ
  have hk1 : ∀ c : κ₁, w (c : Ω) ≤ 1 := fun c => hA₁.2.1 _ (A₁.algebraMap_mem c)
  have hsS1 : ∀ i, w (sS i) ≤ 1 := by
    intro i
    have : sS i = (s i : Ω) - ((s i : Ω) - sS i) := by ring
    rw [this]; exact (w.map_sub _ _).trans (max_le (hk1 _) ((hsw i).le.trans hδ₀1.le))
  set B : Subalgebra κ₂ Ω := A₂ ⊔ Algebra.adjoin κ₂ ((Finset.univ.image sS : Finset Ω) : Set Ω) with hBdef
  have hB : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ B := isAffineModel_sup_adjoin w hA₂ _ (by
    intro z hz; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact ⟨hsL i, hsS1 i⟩)
  have h2B : A₂ ≤ B := le_sup_left
  have hsB : ∀ i, sS i ∈ B := fun i => (le_sup_right : _ ≤ B) (Algebra.subset_adjoin (by simp))
  have hBL : ∀ z ∈ B, z ∈ L₂ := fun z hz => (hB.2.2 z).2 ⟨z, hz, 1, B.one_mem, by simp⟩
  let mB : Ideal B :=
    { carrier := {b | w (b : Ω) < 1}
      add_mem' := fun {a b} ha hb => lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c {b} hb => by
        show w ((c : Ω) * b) < 1
        rw [map_mul]
        calc w (c : Ω) * w (b : Ω) ≤ 1 * w (b : Ω) := mul_le_mul_of_nonneg_right (hB.2.1 _ c.2) (zero_le)
          _ < 1 := by rw [one_mul]; exact hb }
  have : Algebra.FiniteType κ₂ B := ⟨(Subalgebra.fg_top B).2 hB.1⟩
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing κ₂ B
  obtain ⟨G, hG⟩ : mB.FG := IsNoetherian.noetherian _
  have hGw : ∀ d ∈ G, w (d : Ω) < 1 := fun d hd => by
    have : d ∈ mB := hG ▸ Ideal.subset_span hd
    exact this
  set ρG : ℝ≥0 := G.sup (fun d => w (d : Ω)) with hρG
  have hρG1 : ρG < 1 := (Finset.sup_lt_iff (by norm_num)).2 hGw
  have hdρ : ∀ d ∈ G, w (d : Ω) ≤ ρG := fun d hd => Finset.le_sup (f := fun d : B => w (d : Ω)) hd
  have hcomb : ∀ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B, w x < 1 →
      ∃ c : B → Ω, (∀ d, c d ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) ∧ x = ∑ d ∈ G, c d * d := by
    rintro x ⟨g, hg, h, hh, hwh, rfl⟩ hx
    have hgm : (⟨g, hg⟩ : B) ∈ mB := by
      show w g < 1
      rwa [map_div₀, hwh, div_one] at hx
    rw [← hG] at hgm
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hgm
    refine ⟨fun d => (f d : Ω) / h, fun d => ⟨_, (f d).2, h, hh, hwh, rfl⟩, ?_⟩
    have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hwh; exact zero_ne_one hwh
    have := congrArg Subtype.val hf
    simp only [smul_eq_mul] at this
    rw [← this]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    field_simp
  obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one hζ0 hρG1
  have hζL : ζ ∈ L₂ := hBL ζ (h2B hζ)
  set T : Finset Ω := G.image (fun d : B => (d : Ω) ^ k / ζ) with hTdef
  have hT : ∀ z ∈ T, z ∈ L₂ ∧ w z ≤ 1 := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hz
    refine ⟨div_mem (pow_mem (hBL _ d.2) k) hζL, ?_⟩
    rw [map_div₀, map_pow]
    exact (div_le_one₀ hζ0).2 ((pow_le_pow_left₀ (zero_le) (hdρ d hd) k).trans hk.le)
  set A' : Subalgebra κ₂ Ω := B ⊔ Algebra.adjoin κ₂ (T : Set Ω) with hA'def
  have hA' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A' := isAffineModel_sup_adjoin w hB T hT
  have hBA' : B ≤ A' := le_sup_left
  have hTA : ∀ z ∈ T, z ∈ A' := fun z hz => (le_sup_right : _ ≤ A') (Algebra.subset_adjoin hz)
  have hζ' : ζ ∈ A' := hBA' (h2B hζ)
  have hB' := hA'.2.1
  have hcS : ∀ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B, x ∈ adicSeriesSet w A' ζ := fun x hx =>
    mem_adicSeriesSet_of_mem_centerLocalization w hB' (centerLocalization_mono w hBA' hx)
  have hAcB : ∀ x : Ac, (x : Ω) ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := fun x =>
    centerLocalization_mono w (hDA.trans h2B) (by rw [← hD3]; exact x.2)
  have hAcC : Ac ≤ adicSeriesSubring w A' hA'.2.1 ζ hζ' := fun x hx => hcS _ (hAcB ⟨x, hx⟩)
  let inc : Ac →+* adicSeriesSubring w A' hA'.2.1 ζ hζ' := Subring.inclusion hAcC
  have hinc : ∀ x : Ac, ((inc x : adicSeriesSubring w A' hA'.2.1 ζ hζ') : Ω) = x := fun x => rfl
  let zz := adicParameter w A' hA'.2.1 hζ'
  let mkZ := Ideal.Quotient.mk (Ideal.span {zz})
  have : CharP (adicSeriesSubring w A' hA'.2.1 ζ hζ' ⧸ Ideal.span {zz}) p := charP_quotient_span_adicParameter p w hA'.2.1 hζ' hζ1
  let toC : B → adicSeriesSubring w A' hA'.2.1 ζ hζ' := fun d => ⟨d, hcS _ (mem_centerLocalization w d.2)⟩
  let I : Ideal (adicSeriesSubring w A' hA'.2.1 ζ hζ') := Ideal.span ((G.image toC : Finset _) : Set _)
  let N' := I.map mkZ
  have hI : ∀ z : adicSeriesSubring w A' hA'.2.1 ζ hζ', (z : Ω) ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B → w (z : Ω) < 1 → z ∈ I := by
    intro z hz hzw
    obtain ⟨c, hcc, hzc⟩ := hcomb _ hz hzw
    have : z = ∑ d ∈ G, (⟨c d, hcS _ (hcc d)⟩ : adicSeriesSubring w A' hA'.2.1 ζ hζ') * toC d :=
      Subtype.ext (by push_cast; exact hzc)
    rw [this]
    exact Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _
      (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hd)))
  have hIb : ∀ z ∈ I, w (z : Ω) ≤ ρG := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hdρ d hd
    | zero => simp
    | add x y _ _ hx hy =>
      show w ((x : Ω) + (y : Ω)) ≤ ρG
      exact (w.map_add _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      show w ((a : Ω) * (x : Ω)) ≤ ρG
      rw [map_mul]
      calc w (a : Ω) * w (x : Ω) ≤ 1 * ρG := mul_le_mul' (valuation_le_one_of_mem_adicSeriesSet w a.2) hx
        _ = ρG := one_mul _
  have hnil : ∃ a : ℕ, N' ^ a = ⊥ := by
    have hfg : N'.FG := Ideal.FG.map ⟨G.image toC, rfl⟩ mkZ
    have hle : N' ≤ nilradical _ := by
      show Ideal.map mkZ (Ideal.span _) ≤ _
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      refine (mem_nilradical).2 ⟨k, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
      have hdT : (d : Ω) ^ k / ζ ∈ adicSeriesSet w A' ζ :=
        mem_adicSeriesSet_of_mem_centerLocalization w hB' (mem_centerLocalization w (hTA _ (Finset.mem_image_of_mem _ hd)))
      refine ⟨⟨_, hdT⟩, Subtype.ext ?_⟩
      have hζne : ζ ≠ 0 := fun h => by rw [h, map_zero] at hζ0; exact lt_irrefl _ hζ0
      show (d : Ω) ^ k / ζ * ζ = ((toC d : adicSeriesSubring w A' hA'.2.1 ζ hζ') : Ω) ^ k
      rw [div_mul_cancel₀ _ hζne]
    obtain ⟨a, ha⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical hfg).2 hle
    exact ⟨a, by rw [ha, Ideal.zero_eq_bot]⟩
  obtain ⟨a, ha⟩ := hnil
  let q : Ac →+* (adicSeriesSubring w A' hA'.2.1 ζ hζ' ⧸ Ideal.span {zz}) ⧸ N' :=
    (Ideal.Quotient.mk N').comp (mkZ.comp inc)
  have hq0 : ∀ x ∈ nn, q x = 0 := by
    intro x hx
    have hxI : inc x ∈ I := hI _ (hAcB x) (lt_of_le_of_lt (hnn x hx) hρ)
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem mkZ hxI)
  let φ₀' := (Ideal.Quotient.lift nn q hq0).comp φ
  have hφ₀' : ∀ (g : κ₁) (y : Ac), Ideal.Quotient.mk nn y = φ g → φ₀' g = q y := by
    intro g y hy
    show Ideal.Quotient.lift nn q hq0 (φ g) = q y
    rw [← hy, Ideal.Quotient.lift_mk]
  choose yv hyv using fun i => Ideal.Quotient.mk_surjective (φ (s i))
  let sC : Fin e → adicSeriesSubring w A' hA'.2.1 ζ hζ' := fun i => ⟨sS i, hcS _ (mem_centerLocalization w (hsB i))⟩
  have hv : ∀ i, Ideal.Quotient.mk N' (mkZ (sC i)) = φ₀' (s i) := by
    intro i
    rw [hφ₀' (s i) (yv i) (hyv i)]
    show Ideal.Quotient.mk N' (mkZ (sC i)) = Ideal.Quotient.mk N' (mkZ (inc (yv i)))
    rw [Ideal.Quotient.eq, ← map_sub]
    refine Ideal.mem_map_of_mem mkZ (hI _ ?_ ?_)
    · show sS i - (yv i : Ω) ∈ _
      rw [sub_eq_add_neg]
      exact add_mem_centerLocalization w (mem_centerLocalization w (hsB i)) (neg_mem_centerLocalization w (hAcB (yv i)))
    · show w (sS i - (yv i : Ω)) < 1
      have h1 := hφ (s i) (yv i) (hyv i)
      have : sS i - (yv i : Ω) = -((s i : Ω) - sS i) - ((yv i : Ω) - s i) := by ring
      rw [this]
      refine lt_of_le_of_lt ((w.map_sub _ _).trans (max_le_max (by rw [Valuation.map_neg]; exact (hsw i).le) h1))
        (max_lt hδ₀1 hρ)
  obtain ⟨φ₁, ⟨hφ₁, hφ₁s⟩, -⟩ := PBasisProperties.pBasisLiftUniqueOfNilpotent p κ₁ _ s hs N' a ha φ₀' (fun i => mkZ (sC i)) hv
  obtain ⟨ψC, ⟨hψ1, hψs⟩, -⟩ := PBasisProperties.pBasisLiftUniqueOfAdicComplete p κ₁ (adicSeriesSubring w A' hA'.2.1 ζ hζ') s hs (Ideal.span {zz})
    (isAdicComplete_adicSeriesSubring w hA'.2.1 hζ' hc hζ0 hζ1) φ₁ sC (fun i => (hφ₁s i).symm)
  refine ⟨A', hA', h2B.trans hBA', (adicSeriesSubring w A' hA'.2.1 ζ hζ').subtype.comp ψC, fun g => (ψC g).2, fun g => ?_⟩
  set ρ₂ : ℝ≥0 := max (max ρG (w ζ)) ρ with hρ₂
  have hρ₂1 : ρ₂ < 1 := max_lt (max_lt hρG1 hζ1) hρ
  have hrough : ∀ g : κ₁, w (((adicSeriesSubring w A' hA'.2.1 ζ hζ').subtype.comp ψC) g - algebraMap κ₁ Ω g) ≤ ρ₂ := by
    intro g
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ g)
    have h1 : Ideal.Quotient.mk N' (mkZ (ψC g)) = Ideal.Quotient.mk N' (mkZ (inc y)) := by
      have e1 : mkZ (ψC g) = φ₁ g := by rw [← hψ1]; rfl
      have e2 : Ideal.Quotient.mk N' (φ₁ g) = φ₀' g := by rw [← hφ₁]; rfl
      rw [e1, e2, hφ₀' g y hy]; rfl
    rw [Ideal.Quotient.eq, ← map_sub] at h1
    have h2 : ψC g - inc y ∈ Ideal.comap mkZ (Ideal.map mkZ I) := h1
    rw [Ideal.comap_map_of_surjective mkZ Ideal.Quotient.mk_surjective] at h2
    obtain ⟨y₁, hy₁, z₁, hz₁, hsum⟩ := Submodule.mem_sup.1 h2
    have hz₁' : mkZ z₁ = 0 := by simpa using hz₁
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hz₁')
    have hz₁w : w (z₁ : Ω) ≤ w ζ := by
      rw [← hc]
      show w ((c : Ω) * ζ) ≤ w ζ
      rw [map_mul]
      calc w (c : Ω) * w ζ ≤ 1 * w ζ := mul_le_mul_of_nonneg_right (valuation_le_one_of_mem_adicSeriesSet w c.2) (zero_le)
        _ = w ζ := one_mul _
    have hdiff : w ((ψC g : Ω) - y) ≤ max ρG (w ζ) := by
      have : (ψC g : Ω) - y = (y₁ : Ω) + z₁ := by
        exact (congrArg Subtype.val hsum).symm
      rw [this]; exact (w.map_add _ _).trans (max_le_max (hIb _ hy₁) hz₁w)
    have h3 := hφ g y hy
    show w ((ψC g : Ω) - g) ≤ ρ₂
    have : (ψC g : Ω) - g = ((ψC g : Ω) - y) + ((y : Ω) - g) := by ring
    rw [this]
    exact (w.map_add _ _).trans (max_le_max hdiff h3)
  have hbasis : ∀ i, w (((adicSeriesSubring w A' hA'.2.1 ζ hζ').subtype.comp ψC) (s i) - algebraMap κ₁ Ω (s i)) ≤ δ := by
    intro i
    show w ((ψC (s i) : Ω) - s i) ≤ δ
    rw [hψs i]
    show w (sS i - s i) ≤ δ
    rw [← Valuation.map_neg, neg_sub]
    exact (hsw i).le.trans (min_le_left _ _)
  exact ringHomCloseOfCloseOnPBasis p κ₁ Ω s hs w _ (algebraMap κ₁ Ω) ρ₂ δ hρ₂1 (fun g => valuation_le_one_of_mem_adicSeriesSet w (ψC g).2) hk1 hrough hbasis g

theorem existsApproxRingHomToSeries : ExistsApproxRingHomToSeries.{u} p := existsApproxRingHomToSeries_of_existsCloseLiftOfGroundField p (existsCloseLiftOfGroundField p)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow
