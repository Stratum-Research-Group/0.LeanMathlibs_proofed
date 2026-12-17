import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.InitialChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PPowerSpanLocalized
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeStepMonomials
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PBasisOfAdicFiner
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def StateCompletionFinitelyPSpanned : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ),
      ∃ (n : ℕ) (t : Fin n → Ω), (∀ i, t i ∈ σ.centerSubring) ∧ PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w σ.centerSubring) t

namespace BoundaryLocalization
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure

variable {p} {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

def pPowerSpanLocalizedBoundary (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) {N : ℕ} (τ : Fin N → Ω) : Set Ω :=
  {g | ∃ m : ℕ, (∏ j, x j) ^ (p * m) * g ∈ pPowerSpan p w R τ}

def pPowerSpanLocalizedBoundarySubring (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) (hx : ∀ i, x i ∈ adicCompletion w R)
    {N : ℕ} (τ : Fin N → Ω) (hτ : ∀ i, τ i ∈ adicCompletion w R) : Subring Ω where
  carrier := pPowerSpanLocalizedBoundary (p := p) (w := w) R x τ
  zero_mem' := ⟨0, by simpa using zero_mem_pPowerSpan (p := p) (w := w) R τ⟩
  one_mem' := ⟨0, by rw [Nat.mul_zero, pow_zero, mul_one]; exact (pPowerSpanSubring (p := p) R hw τ hτ).one_mem⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', ?_⟩
    have hμ : (∏ j, x j) ∈ adicCompletion w R := (completionSubring w R hw).prod_mem fun i _ => hx i
    have e : (∏ j, x j) ^ (p * (m + m')) * (a + b) = ((∏ j, x j) ^ m') ^ p * ((∏ j, x j) ^ (p * m) * a) +
        ((∏ j, x j) ^ m) ^ p * ((∏ j, x j) ^ (p * m') * b) := by ring
    rw [e]
    exact add_mem_pPowerSpan R τ (frobenius_mul_mem_pPowerSpan R hw τ hm ((completionSubring w R hw).pow_mem hμ _))
      (frobenius_mul_mem_pPowerSpan R hw τ hm' ((completionSubring w R hw).pow_mem hμ _))
  neg_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨m, by rw [mul_neg]; exact neg_mem_pPowerSpan R τ hm⟩
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', ?_⟩
    have e : (∏ j, x j) ^ (p * (m + m')) * (a * b) =
        ((∏ j, x j) ^ (p * m) * a) * ((∏ j, x j) ^ (p * m') * b) := by ring
    rw [e]; exact mul_mem_pPowerSpan R hw τ hτ hm hm'

theorem mem_pPowerSpanLocalizedBoundary_of_pow_mul_mem (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) {N : ℕ} (τ : Fin N → Ω)
    {y a : Ω} (hy0 : y ≠ 0) (k : ℕ) (hk : (∏ j, x j) ^ k / y ∈ adicCompletion w R)
    (ha : y ^ p * a ∈ pPowerSpanLocalizedBoundary (p := p) (w := w) R x τ) : a ∈ pPowerSpanLocalizedBoundary (p := p) (w := w) R x τ := by
  obtain ⟨m, hm⟩ := ha
  refine ⟨m + k, ?_⟩
  have e : (∏ j, x j) ^ (p * (m + k)) * a = ((∏ j, x j) ^ k / y) ^ p * ((∏ j, x j) ^ (p * m) * (y ^ p * a)) := by
    have hyp : y ^ p ≠ 0 := pow_ne_zero _ hy0
    rw [div_pow, ← pow_mul, mul_comm k p, mul_add, pow_add]
    field_simp
  rw [e]
  exact frobenius_mul_mem_pPowerSpan R hw τ hm hk

theorem inv_mem_pPowerSpanLocalizedBoundarySubring (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) (hx : ∀ i, x i ∈ adicCompletion w R)
    {N : ℕ} (τ : Fin N → Ω) (hτ : ∀ i, τ i ∈ adicCompletion w R) {y : Ω} (hy : y ∈ pPowerSpanLocalizedBoundarySubring (p := p) R hw x hx τ hτ)
    (hy0 : y ≠ 0) (k : ℕ) (hk : (∏ j, x j) ^ k / y ∈ adicCompletion w R) : y⁻¹ ∈ pPowerSpanLocalizedBoundarySubring (p := p) R hw x hx τ hτ := by
  refine mem_pPowerSpanLocalizedBoundary_of_pow_mul_mem R hw x τ hy0 k hk ?_
  have e : y ^ p * y⁻¹ = y ^ (p - 1) := by
    rw [pow_sub₀ y hy0 (Fact.out : p.Prime).one_le, pow_one]
  rw [e]
  exact (pPowerSpanLocalizedBoundarySubring (p := p) R hw x hx τ hτ).pow_mem hy _

theorem mem_subring_of_mem_sup_adjoin {κ : Subfield Ω} (S' : Subalgebra κ Ω) (U : Ω) (G : Subring Ω) (hS : ∀ z ∈ S', z ∈ G)
    (hU : U ∈ G) : ∀ z ∈ S' ⊔ Algebra.adjoin κ {U}, z ∈ G := by
  let G' : Subalgebra κ Ω := { G with algebraMap_mem' := fun c => hS _ (S'.algebraMap_mem c) }
  have h : S' ⊔ Algebra.adjoin κ {U} ≤ G' :=
    sup_le (fun z hz => hS z hz) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hU))
  exact fun z hz => h hz

theorem closure_centerLocalization_le {κ : Subfield Ω} (D : Subalgebra κ Ω) (G : Subring Ω) (hD : ∀ z ∈ D, z ∈ G)
    (hinv : ∀ h ∈ D, w h = 1 → h⁻¹ ∈ G) : Subring.closure (Desingularization.LogResolution.LocalMonomialization.centerLocalization w D) ≤ G := by
  rw [Subring.closure_le]
  rintro _ ⟨g, hg, h, hh, hwh, rfl⟩
  rw [div_eq_mul_inv]; exact G.mul_mem (hD g hg) (hinv h hh hwh)

theorem valuation_le_one_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {g : Ω} (hg : g ∈ C.ambientSubring) :
    w g ≤ 1 := by
  obtain ⟨z, hz, rfl⟩ := (show g ∈ C.S.map l.val from hg)
  obtain ⟨_, _, _, hle, _⟩ := C.regm
  exact hle ⟨z, hz⟩

variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem valuation_centerRing_le_one (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : ∀ y : σ.centerSubring, w (y : Ω) ≤ 1 := by
  have hle : σ.centerSubring ≤ w.integer := by
    refine closure_centerLocalization_le _ _ ?_ ?_
    · exact mem_subring_of_mem_sup_adjoin _ _ _ (fun z hz => valuation_le_one_of_mem_ambientSubring σ.ch hz) (le_of_lt σ.hU)
    · intro h _ hwh
      show w h⁻¹ ≤ 1
      rw [map_inv₀, hwh, inv_one]
  exact fun y => hle y.2

theorem isMonomialInCompletion_coord (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) (i : Fin r) : IsMonomialInCompletion w R x (x i) := by
  classical
  refine ⟨1, mem_adicCompletion_of_mem w R R.one_mem, one_ne_zero, by simpa using mem_adicCompletion_of_mem w R R.one_mem, Pi.single i 1, ?_⟩
  rw [one_mul, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem isPPowerInvariant_of_pSpansWithin (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω)
    (hx : ∀ i, x i ∈ adicCompletion w R) {N : ℕ} (τ : Fin N → Ω) {n : ℕ} (t : Fin n → Ω)
    (hspan : PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w R) t)
    (hmon : ∀ I : Fin n → Fin p, ∃ m : ℕ, (∏ i, x i) ^ (p * m) * PBasisAndFrobeniusFiniteness.pMonomial p t I ∈ pPowerSpan p w R τ) :
    IsPPowerInvariant (p := p) w R x τ := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := hspan f hf
  choose m hm using hmon
  set M := ∑ I, m I with hM
  have hμ : (∏ i, x i) ∈ adicCompletion w R := (completionSubring w R hw).prod_mem fun i _ => hx i
  have key : ∀ I, (∏ i, x i) ^ (p * M) * PBasisAndFrobeniusFiniteness.pMonomial p t I ∈ pPowerSpan p w R τ := fun I =>
    pow_mul_mem_pPowerSpan_of_le R hw hμ τ (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ I)) (hm I)
  have hsum : (∏ i, x i) ^ (p * M) * ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * c I ^ p ∈ pPowerSpan p w R τ := by
    rw [Finset.mul_sum]
    refine sum_mem_pPowerSpan R τ _ _ fun I _ => ?_
    have e : (∏ i, x i) ^ (p * M) * (PBasisAndFrobeniusFiniteness.pMonomial p t I * c I ^ p) =
        c I ^ p * ((∏ i, x i) ^ (p * M) * PBasisAndFrobeniusFiniteness.pMonomial p t I) := by ring
    rw [e]
    exact frobenius_mul_mem_pPowerSpan R hw τ (key I) (hc I)
  obtain ⟨a, ha, he⟩ := hsum
  exact ⟨M, a, ha, he⟩

end BoundaryLocalization

def InitialPowerInvariant : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω) (n : ℕ), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) →
    Algebra.trdeg κ l = n → Transcendental l T → ThickLocalUniformization.IsThick p (Desingularization.restrict w (l ⊔ κ⟮T⟯)) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l) →
    Desingularization.LogResolution.LocalMonomialization.SameRatRankResTrdeg w l (l ⊔ κ⟮T⟯) →
    ∀ (Al A₀ : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) (T' : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)),
      Al.FG → (∀ g ∈ Al, ((g : Ω)) ∈ l ∧ w g ≤ 1) → (∀ f ∈ l, ∃ a ∈ Al, ∃ b ∈ Al, f = (a : Ω) / b) →
      w (T' : Ω) < 1 → (l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) = l ⊔ κ⟮T⟯ →
      (∀ g, g ∈ A₀ ↔ g ∈ Al ⊔ Algebra.adjoin κ {T'}) →
      ∀ (N : ℕ) (τ : Fin N → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      ∀ b₀ ∈ Al, IsPSpanningMultiplier p A₀ τ b₀ →
      ∀ {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : ThickUniformizationState p w κ K₀ n₀ r₀ d₀ ψ), σ.U = T' → (σ.l : Set Ω) = l → σ.κ = κ →
        (∀ g ∈ Al, ((g : Ω)) ∈ σ.ch.ambientSubring) →
        BaseLeMonomialFractionRing p w ((Al.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val : Subalgebra κ Ω) : Set Ω) σ.ch →
        IsMonomialInChart p w σ.ch (b₀ : Ω) →
        IsPPowerInvariant (p := p) w σ.centerSubring (σ.ch.boundary p w) (fun i => (τ i : Ω)) ∧ ∀ i, ((τ i : Ω)) ∈ adicCompletion w σ.centerSubring

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.BoundaryLocalization Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure

theorem initialPowerInvariant_of_completionFinitelyPSpanned {p : ℕ} [Fact p.Prime] (hS : StateCompletionFinitelyPSpanned.{u} p) : InitialPowerInvariant.{u} p := by
  intro Ω _ _ _ w hc κ l T n hκ hl hn hT hth hthl hrs Al A₀ T' hAlfg hAl hAlfrac hT'1 hT'gen hA₀ N τ hτA hτpb
    b₀ hb₀Al hB1 K₀ n₀ r₀ d₀ ψ σ hσU hσl hσκ hAlR hDen hb₀m
  classical
  have hw : ∀ y : σ.centerSubring, w (y : Ω) ≤ 1 := valuation_centerRing_le_one σ
  have hx0 : ∀ i, σ.ch.boundary p w i ≠ 0 := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_ne_zero σ.ch
  have hxR : ∀ i, σ.ch.boundary p w i ∈ σ.centerSubring := fun i => mem_of_mem_chart_ambientSubring (boundary_mem_ambientSubring σ.ch i)
  have hxH : ∀ i, σ.ch.boundary p w i ∈ adicCompletion w σ.centerSubring := fun i => mem_adicCompletion_of_mem w _ (hxR i)
  have hCR : ∀ f ∈ σ.ch.ambientSubring, f ∈ adicCompletion w σ.centerSubring := fun f hf => mem_adicCompletion_of_mem w _ (mem_of_mem_chart_ambientSubring hf)
  have hmono : ∀ g, IsMonomialInChart p w σ.ch g → g ≠ 0 ∧ ∃ k : ℕ, (∏ i, σ.ch.boundary p w i) ^ k / g ∈ adicCompletion w σ.centerSubring := by
    intro g hg
    have hM := isMonomialInCompletion_of_isMonomialInChart σ.ch σ.centerSubring hw _ hx0 hCR (fun i => isMonomialInCompletion_coord σ.centerSubring _ i) hg
    exact ⟨ne_zero_of_isMonomialInCompletion w σ.centerSubring _ hx0 hM, exists_pow_prod_div_mem_adicCompletion w σ.centerSubring hw _ hx0 hxR hM⟩
  have hκR : ∀ c : κ, ((c : Ω)) ∈ σ.centerSubring := by
    intro c
    have hc' : (c : Ω) ∈ σ.κ := by rw [hσκ]; exact c.2
    exact mem_of_mem_chart_ambientSubring ((σ.ch.S.map σ.l.val).algebraMap_mem (⟨(c : Ω), hc'⟩ : σ.κ))
  let GK : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) :=
    { carrier := {g | ((g : Ω)) ∈ σ.centerSubring}
      mul_mem' := fun {a b} ha hb => by
        show ((a * b : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) : Ω) ∈ σ.centerSubring
        push_cast; exact σ.centerSubring.mul_mem ha hb
      add_mem' := fun {a b} ha hb => by
        show ((a + b : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) : Ω) ∈ σ.centerSubring
        push_cast; exact σ.centerSubring.add_mem ha hb
      algebraMap_mem' := fun c => hκR c }
  have hT'A : T' ∈ A₀ := (hA₀ T').2 ((le_sup_right : Algebra.adjoin κ {T'} ≤ Al ⊔ Algebra.adjoin κ {T'})
    (Algebra.subset_adjoin rfl))
  have hA₀R : ∀ g ∈ A₀, ((g : Ω)) ∈ σ.centerSubring := by
    intro g hg
    have hle : Al ⊔ Algebra.adjoin κ {T'} ≤ GK := by
      refine sup_le (fun a ha => mem_of_mem_chart_ambientSubring (hAlR a ha)) (Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_))
      show ((T' : Ω)) ∈ σ.centerSubring
      rw [← hσU]; exact U_mem_centerRing _
    exact hle ((hA₀ g).1 hg)
  have hτH : ∀ i, ((τ i : Ω)) ∈ adicCompletion w σ.centerSubring := fun i => mem_adicCompletion_of_mem w _ (hA₀R _ (hτA i))
  let G := pPowerSpanLocalizedBoundarySubring (p := p) σ.centerSubring hw (σ.ch.boundary p w) hxH (fun i => (τ i : Ω)) hτH
  obtain ⟨hb₀0, k₀, hk₀⟩ := hmono _ hb₀m
  have hA₀G : ∀ a ∈ A₀, ((a : Ω)) ∈ G := by
    intro a ha
    obtain ⟨c, hcA, hce⟩ := hB1.2.2 a ha
    refine mem_pPowerSpanLocalizedBoundary_of_pow_mul_mem σ.centerSubring hw _ _ hb₀0 k₀ hk₀ ⟨0, ?_⟩
    rw [Nat.mul_zero, pow_zero, one_mul]
    refine ⟨fun I => (c I : Ω), fun I => mem_adicCompletion_of_mem w _ (hA₀R _ (hcA I)), ?_⟩
    have := congrArg (fun z : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) => (z : Ω)) hce
    push_cast at this
    exact this
  obtain ⟨s, b, hsA, hbA, ⟨bl, hbl, hbm⟩, hBsub⟩ := hDen
  have hAG : Subring.closure ((Al.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val : Subalgebra κ Ω) : Set Ω) ≤ G := by
    rw [Subring.closure_le]
    rintro _ ⟨a, ha, rfl⟩
    exact hA₀G a ((hA₀ a).2 ((le_sup_left : Al ≤ Al ⊔ Algebra.adjoin κ {T'}) ha))
  obtain ⟨hb0, kb, hkb⟩ := hmono b ⟨bl, hbl, hbm⟩
  have hbinv : b⁻¹ ∈ G := inv_mem_pPowerSpanLocalizedBoundarySubring σ.centerSubring hw _ hxH _ hτH (hAG hbA) hb0 kb hkb
  have hBMemG : ∀ z ∈ σ.ch.B, ((z : Ω)) ∈ G := by
    intro z hz
    have h1 := hBsub (Subalgebra.mem_map.mpr ⟨z, hz, rfl⟩)
    refine (Subring.closure_le.mpr ?_) h1
    rintro y (hy | ⟨a, ha, rfl⟩)
    · exact hAG (Subring.subset_closure hy)
    · show a / b ∈ G
      rw [div_eq_mul_inv]; exact G.mul_mem (hAG (hsA a ha)) hbinv
  have hDinv : ∀ h ∈ σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U}, w h = 1 → h⁻¹ ∈ σ.centerSubring := by
    intro h hh hwh
    show h⁻¹ ∈ Subring.closure _
    exact Subring.subset_closure ⟨1, Subalgebra.one_mem _, h, hh, hwh, (one_div h).symm⟩
  have hGinv : ∀ h ∈ σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U}, w h = 1 → h ∈ G → h⁻¹ ∈ G := by
    intro h hh hwh hG
    have h0 : h ≠ 0 := by intro h0; rw [h0, map_zero] at hwh; exact zero_ne_one hwh
    refine inv_mem_pPowerSpanLocalizedBoundarySubring σ.centerSubring hw _ hxH _ hτH hG h0 0 ?_
    rw [pow_zero, one_div]
    exact mem_adicCompletion_of_mem w _ (hDinv h hh hwh)
  have hSG : ∀ z ∈ σ.ch.S.map σ.l.val, z ∈ G := by
    intro z hz
    obtain ⟨s', hs', rfl⟩ := Subalgebra.mem_map.mp hz
    obtain ⟨g, hg, h, hh, hwh, hsgh⟩ := (σ.ch.loc s').mp hs'
    have hhS : h ∈ σ.ch.S := (σ.ch.loc h).mpr ⟨h, hh, 1, Subalgebra.one_mem _, map_one _, (div_one h).symm⟩
    have hhD : ((h : Ω)) ∈ σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U} :=
      (le_sup_left : σ.ch.S.map σ.l.val ≤ _) (Subalgebra.mem_map.mpr ⟨h, hhS, rfl⟩)
    have hwh' : w (h : Ω) = 1 := hwh
    have e : ((s' : Ω)) = (g : Ω) * ((h : Ω))⁻¹ := by rw [hsgh, ← div_eq_mul_inv]; push_cast; rfl
    show ((s' : Ω)) ∈ G
    rw [e]
    exact G.mul_mem (hBMemG g hg) (hGinv _ hhD hwh' (hBMemG h hh))
  have hUG : σ.U ∈ G := by rw [hσU]; exact hA₀G T' hT'A
  have hDG := mem_subring_of_mem_sup_adjoin _ _ G hSG hUG
  have hRG : σ.centerSubring ≤ G := closure_centerLocalization_le _ G hDG (fun h hh hwh => hGinv h hh hwh (hDG h hh))
  obtain ⟨n', t, htR, hspan⟩ := hS Ω w hc σ
  exact ⟨isPPowerInvariant_of_pSpansWithin σ.centerSubring hw _ hxH _ t hspan (pMonomial_mem_pPowerSpan_of_coord σ.centerSubring hw _ _ hτH t (fun i => hRG (htR i))), hτH⟩

section
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialExpansion Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

theorem pSpansWithin_adicCompletion_of_pSpansWithin {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
    (hcomp : ThickLocalUniformization.IsCompleteValuation w) (R : Subring Ω) [IsLocalRing R] [IsNoetherianRing R]
    (hR : ∀ f : R, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1))
    (n : ℕ) (t : Fin n → Ω) (htR : ∀ i, t i ∈ R) (hsp : PBasisAndFrobeniusFiniteness.PSpansWithin p (R : Set Ω) t)
    (hind : ∀ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ R) → ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p = 0 → ∀ I, a I = 0) :
    PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w R) t := by
  have hw : ∀ x : R, w (x : Ω) ≤ 1 := fun x => (hR x).1
  have hII : spanValuationLtOne w R = IsLocalRing.maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.span_le]; intro x hx; exact (hR x).2.2 hx
    · intro x hx; exact Ideal.subset_span ((hR x).2.1 hx)
  have hMw : ∀ x ∈ IsLocalRing.maximalIdeal R, w (x : Ω) < 1 := fun x hx => (hR x).2.1 hx
  obtain ⟨c, hc1, hMc⟩ := exists_lt_one_le_closedBallIdeal w R hw _ hMw
  have hMfg : (IsLocalRing.maximalIdeal R).FG := IsNoetherian.noetherian _
  have ht1 : ∀ i, w (t i) ≤ 1 := fun i => hw ⟨t i, htR i⟩
  choose K hK using exists_pow_coeff_mem_pow_of_eq_sum_pMonomial p R t hsp hind _ hMfg
  intro f hf
  obtain ⟨r, hr, hlim⟩ := hf
  choose a ha hra using fun N => hsp (r N : Ω) (r N).2
  have key : ∀ k N' N, K k ≤ N' → N' ≤ N → ∀ I, ∃ h : a N I - a N' I ∈ R,
      (⟨_, h⟩ : R) ∈ IsLocalRing.maximalIdeal R ^ k := by
    intro k N' N hk hle
    refine hK k (r N - r N') ?_ (fun I => a N I - a N' I) (fun I => R.sub_mem (ha N I) (ha N' I)) ?_
    · have : r N - r N' ∈ spanValuationLtOne w R ^ N' := sub_mem_pow_of_succ_sub_mem_pow hr N' N hle
      rw [hII] at this
      exact Ideal.pow_le_pow_right hk this
    · push_cast
      rw [hra N, hra N']
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
  let Km : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup K + k
  have hKm : ∀ k, K k ≤ Km k := fun k =>
    (Finset.le_sup (f := K) (Finset.mem_range.2 (Nat.lt_succ_self k))).trans (Nat.le_add_right _ _)
  have hKmono : ∀ k, Km k ≤ Km (k + 1) := fun k =>
    Nat.add_le_add (Finset.sup_mono (Finset.range_subset_range.2 (Nat.le_succ _))) (Nat.le_succ _)
  have hKk : ∀ k, k ≤ Km k := fun k => Nat.le_add_left _ _
  let s : (Fin n → Fin p) → ℕ → R := fun I k => ⟨a (Km k) I, ha _ I⟩
  have hs : ∀ I k, s I (k + 1) - s I k ∈ IsLocalRing.maximalIdeal R ^ k := by
    intro I k
    obtain ⟨h, hm⟩ := key k (Km k) (Km (k + 1)) (hKm k) (hKmono k) I
    have e : s I (k + 1) - s I k = ⟨_, h⟩ := Subtype.ext rfl
    rw [e]
    exact hm
  have hsm : ∀ I k m, k ≤ m → w ((s I m : Ω) - s I k) ≤ c ^ k := by
    intro I k m hkm
    have h1 := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialExpansion.pow_le_closedBallIdeal_pow w R hw hMc k (sub_mem_pow_of_succ_sub_mem_pow (hs I) k m hkm)
    rw [mem_closedBallIdeal] at h1
    push_cast at h1
    exact h1
  have hcau : ∀ I, ∃ α : Ω, ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ k ≥ N, w ((s I k : Ω) - α) < ε := by
    intro I
    refine hcomp (fun k => (s I k : Ω)) fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc1
    refine ⟨N, fun m hm k hk => ?_⟩
    rcases le_total k m with hkm | hmk
    · exact (hsm I k m hkm).trans_lt ((pow_le_pow_right_of_le_one' hc1.le hk).trans_lt hN)
    · rw [Valuation.map_sub_swap]
      exact (hsm I m k hmk).trans_lt ((pow_le_pow_right_of_le_one' hc1.le hm).trans_lt hN)
  choose α hα using hcau
  refine ⟨α, fun I => ⟨s I, fun k => by show _ ∈ spanValuationLtOne w R ^ k; rw [hII]; exact hs I k, fun ε hε => ?_⟩, ?_⟩
  · obtain ⟨N, hN⟩ := hα I ε hε
    exact ⟨N, fun k hk => by rw [Valuation.map_sub_swap]; exact hN k hk⟩
  · have hsr : ∀ k, ((r (Km k) : R) : Ω) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * (s I k : Ω) ^ p := fun k => hra (Km k)
    apply eq_of_sub_eq_zero
    apply eq_zero_of_forall_valuation_lt w
    intro ε hε
    have hε2 : ε / 2 < ε := half_lt_self hε
    have hε' : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
    choose NI hNI using fun I => hα I _ hε'
    obtain ⟨N0, hN0⟩ := hlim ε hε
    have e : ∀ k, f - ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * α I ^ p =
        (f - r (Km k)) + ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * ((s I k : Ω) - α I) ^ p := by
      intro k
      rw [hsr k]
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e (max N0 (Finset.univ.sup NI))]
    refine w.map_add_lt (hN0 _ ((le_max_left _ _).trans (hKk _))) ?_
    refine lt_of_le_of_lt (valuation_sum_pMonomial_mul_pow_le p t w ht1 _ _ (min_le_right _ _) fun I => (hNI I _ ?_).le)
      ((min_le_left _ _).trans_lt hε2)
    exact (Finset.le_sup (f := NI) (Finset.mem_univ I)).trans (le_max_right _ _)

end

theorem stateCompletionFinitelyPSpanned_of_stateRingProperties {p : ℕ} [Fact p.Prime] (hI : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p) : StateCompletionFinitelyPSpanned.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n₀ r₀ d₀ ψ σ
  obtain ⟨i1, i2, hdom, htop, n, t, ht, hsp, hind⟩ := hI Ω w hc σ
  exact ⟨n, t, ht, (completionPBasisOfPBasisOfAdicFiner p Ω w hc σ.centerSubring hdom htop n t ht hsp hind).1⟩

theorem initialPowerInvariant_of_stateRingProperties {p : ℕ} [Fact p.Prime] (hI : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p) : InitialPowerInvariant.{u} p :=
  initialPowerInvariant_of_completionFinitelyPSpanned (stateCompletionFinitelyPSpanned_of_stateRingProperties hI)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
