import Desingularization.SemistableReduction.SeriesFamilies.StrictlyStableIdealExtension
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_rad_of_pow_mem {R : Subalgebra k K} {S T : Set K} (hS : S ⊆ R)
    (h : ∀ x ∈ S, ∃ n : ℕ, x ^ n ∈ Desingularization.LogRegularModels.spanIn R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.radical R T := by
  let I : Ideal R := (Submodule.span R T).comap (Algebra.linearMap R K)
  have key : ∀ x ∈ Submodule.span R S, ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ I.radical := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, hn⟩ := h x hx
      exact ⟨hS hx, n, Submodule.mem_comap.2 (by simpa [Desingularization.LogRegularModels.spanIn] using hn)⟩
    | zero => exact ⟨zero_mem _, I.radical.zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      exact ⟨add_mem hx1 hy1, I.radical.add_mem hx2 hy2⟩
    | smul a x _ hx =>
      obtain ⟨hx1, hx2⟩ := hx
      exact ⟨mul_mem a.2 hx1, I.radical.mul_mem_left a hx2⟩
  intro x hx
  obtain ⟨hx1, n, hn⟩ := key x hx
  exact ⟨hx1, n, by simpa [Desingularization.LogRegularModels.spanIn, I] using hn⟩

theorem powIdeal_span_singleton {P : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {x : K} (n : ℕ) (h : P R = Desingularization.LogRegularModels.spanIn R {x}) :
    powIdeal P n R = Desingularization.LogRegularModels.spanIn R {x ^ n} := by
  unfold powIdeal
  rw [h, Desingularization.LogRegularModels.spanIn, Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]
  rfl

theorem mulIdeal_span_singleton {P Q : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {x y : K} (hP : P R = Desingularization.LogRegularModels.spanIn R {x})
    (hQ : Q R = Desingularization.LogRegularModels.spanIn R {y}) : mulIdeal P Q R = Desingularization.LogRegularModels.spanIn R {x * y} := by
  unfold mulIdeal
  rw [hP, hQ]
  have : {f | ∃ a ∈ Desingularization.LogRegularModels.spanIn R {x}, ∃ b ∈ Desingularization.LogRegularModels.spanIn R {y}, f = a * b} =
      ((Submodule.span R {x} : Submodule R K) : Set K) * ((Submodule.span R {y} : Submodule R K) : Set K) := by
    ext f; simp only [Desingularization.LogRegularModels.spanIn, Set.mem_ofPred_eq, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  rw [this, Desingularization.LogRegularModels.spanIn, ← Submodule.mul_eq_span_mul_set, Submodule.span_mul_span, Set.singleton_mul_singleton]
  rfl
end

variable (k : Type u) [Field k]

theorem monomialIsQuotientOfStable_of_closureExtensionProperties (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hNb : NormalizedBlowupChartDescription k) (hM : NormalizedBlowupModelProperties k) (hCG : ClosureExtensionProperties k)
    (hSt : StableIdealSheafProperties k) (hCL : ChainLiftsToBlowupOpen k) (hBB : BlowupCompositionStable k) (hSO : IsStableUnderIdealOps k) : MonomialIsQuotientOfStable k := by
  intro A s hs R hR m hm
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.F.X := A.F.var
  have hmX : A.F.IsNormalizedBlowupModel A.F.X := (hM.self A.F).1
  have hXo : Desingularization.LogRegularModels.IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt hXv hR⟩
  have hmW : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := hM.isModel_blowup hmX hs.1
  obtain ⟨hWv, hWinv, -, hπW, -, -⟩ := hM.var hmW
  have hWo : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨-, c', hct, hsame⟩ := hCL A.c hmX hXo A.F.inv s (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) hs hWo
  have hR' := hR
  obtain ⟨R₀, hR₀, j₀, hj₀, hj₀0, -, -, -, hdom⟩ := hR'
  obtain ⟨A₁, hA₁, hRA₁, hA₁W⟩ := hV.pt hWv hR
  obtain ⟨S, hSfin, hSA, -, hSgen⟩ := hπW.1 A₁ hA₁ hA₁W
  have hRloc := hB.spec_iff.1 hRA₁
  obtain ⟨hmR, hm0, hmrad⟩ := hm
  have hex : ∀ x ∈ S, ∃ r ∈ R, ∃ n : ℕ, x ^ n = r * m := by
    intro x hx
    have hxπ : x ∈ Desingularization.LogRegularModels.pullback A.F.X A.F.π R := by rw [hSgen R hRA₁]; exact Submodule.subset_span hx
    obtain ⟨-, n, hn⟩ := hmrad hxπ
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
    exact ⟨r, r.2, n, by rw [← hr, Algebra.smul_def]; rfl⟩
  choose! r hrR n hn using hex
  obtain ⟨f, hfA, hfU, hT⟩ := hB.spread hRA₁ ((hSfin.image r).insert m) (by
    intro x hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact hmR
    · exact hrR y hy)
  obtain ⟨hA₀, hA₀spec⟩ := hB.away_chart hA₁ hfA hfU.2.1
  have hRA₀ : R ∈ Desingularization.LogRegularModels.spec (away A₁ f) := by rw [hA₀spec]; exact ⟨hRA₁, hfU⟩
  have hA₀A₁ : Desingularization.LogRegularModels.spec (away A₁ f) ⊆ Desingularization.LogRegularModels.spec A₁ := by rw [hA₀spec]; exact fun R' h => h.1
  have hle : ∀ R' ∈ Desingularization.LogRegularModels.spec (away A₁ f), away A₁ f ≤ R' := fun R' h => (hB.spec_iff.1 h).2.1
  have hle1 : ∀ R' ∈ Desingularization.LogRegularModels.spec A₁, A₁ ≤ R' := fun R' h => (hB.spec_iff.1 h).2.1
  have hmA₀ : m ∈ away A₁ f := hT (Set.mem_insert _ _)
  have hrA₀ : ∀ x ∈ S, r x ∈ away A₁ f := fun x hx => hT (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)
  have hVo : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.spec (away A₁ f)) (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) :=
    ⟨hA₀A₁.trans hA₁W, fun R' h => ⟨away A₁ f, hA₀, h, subset_rfl⟩⟩
  let J : Desingularization.LogRegularModels.IdealSheaf k A.K := fun R' => Desingularization.LogRegularModels.spanIn R' {m}
  have hmono : ∀ R' ∈ Desingularization.LogRegularModels.spec (away A₁ f), m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R' := by
    intro R' hR'
    refine ⟨hle R' hR' hmA₀, hm0, ?_⟩
    rw [hSgen R' (hA₀A₁ hR')]
    apply spanIn_subset_rad_of_pow_mem (fun x hx => hle1 R' (hA₀A₁ hR') (hSA hx))
    intro x hx
    refine ⟨n x, ?_⟩
    rw [hn x hx]
    exact Submodule.mem_span_singleton.2 ⟨⟨r x, hle R' hR' (hrA₀ x hx)⟩, rfl⟩
  have hJidl : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.spec (away A₁ f)) J := by
    intro A' hA' hA'V
    refine ⟨{m}, Set.finite_singleton m, ?_, ⟨m, rfl, hm0⟩, fun R' _ => rfl⟩
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact hB.mem_local.2 fun R' hR' => hle R' (hA'V hR') hmA₀
  have hJmono : ∀ R' ∈ Desingularization.LogRegularModels.spec (away A₁ f), Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback A.F.X A.F.π) J R' := by
    intro R' hR'
    apply Set.Subset.antisymm
    · exact SetLike.coe_subset_coe.2 (Submodule.span_mono
        (Set.singleton_subset_iff.2 ⟨Submodule.subset_span rfl, hmono R' hR'⟩))
    · exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 fun x hx => hx.1)
  have hJ' : IsStrictlyStable c' (Desingularization.LogRegularModels.spec (away A₁ f)) J := hSt.mono c' hmW hWo hWinv _ J hVo hJidl hJmono
  have hJs : IsStrictlyStable A.c (Desingularization.LogRegularModels.spec (away A₁ f)) J := isStrictlyStable_transfer_symm_of_samePresentations A.c c' hct hsame hVo.1 hJ'
  have hcos : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.spec (away A₁ f)) J A.uniformizerIdeal := fun R' hR' x hx => by
    obtain ⟨h1, n, h2⟩ := (hmono R' hR').2.2 hx
    exact ⟨h1, n, Submodule.subset_span h2⟩
  obtain ⟨I, d, hIst, -, hpull⟩ := extendStrictlyStableIdeal_of_closureExtensionProperties k hV hI hM hCG hSt hCL hBB A s _ J hs hVo ⟨R, hRA₀⟩ hJs hcos
  obtain ⟨-, -, hprinc, -⟩ := hNb.var hXv hs.1.1
  obtain ⟨g, hg⟩ := hprinc R hR
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : j₀ ∈ Desingularization.LogRegularModels.pullback A.F.X s R := Submodule.subset_span ⟨R₀, hR₀, hdom, hj₀⟩
    rw [hg] at this
    simp [Desingularization.LogRegularModels.spanIn] at this
    exact hj₀0 this
  refine ⟨I, powIdeal s d, g ^ d, hIst, ((hSO A.K A.j A.F A.c).2 s s hs hs).2.2 d, pow_ne_zero _ hg0, ?_, ?_⟩
  · rw [hpull R hRA₀, mulIdeal_span_singleton (powIdeal_span_singleton d hg) rfl, mul_comm]
  · rw [(hI.pull_ops (I := s) (J := s) hXv hRloc.1 ⟨R₀, hR₀, hdom⟩).2.2 d]
    exact powIdeal_span_singleton d hg

end Desingularization.SemistableReduction.BallFamilies.ExtendStrictlyStableIdeal
