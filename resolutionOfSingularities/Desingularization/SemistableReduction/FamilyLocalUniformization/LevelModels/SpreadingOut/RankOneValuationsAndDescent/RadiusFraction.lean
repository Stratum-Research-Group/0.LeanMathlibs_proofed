import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.PrimeComap
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionComap
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleDescentFormField
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_span_range_subring {σ : Type} (A₀ : Subalgebra g.vE.integer K)
    (Bc : Subalgebra g.vE.integer (MvPowerSeries σ K)) (s : MvPolynomial σ A₀ →+* Bc)
    (hsC : ∀ a : A₀, (s (MvPolynomial.C a) : MvPowerSeries σ K) = C (a : K))
    (s₀ : Finset K) (hs₀ : Algebra.adjoin g.vE.integer (s₀ : Set K) = A₀) (Y : Set Bc)
    (htop : Subring.closure (Set.range s ∪ Y) = ⊤) (W : Subring Bc) (hY : Y ⊆ W) (hX : ∀ i, s (MvPolynomial.X i) ∈ W)
    (hs₀W : ∀ x ∈ s₀, ∃ w : W, ((w : Bc) : MvPowerSeries σ K) = C x) (x : Bc) :
    (x : MvPowerSeries σ K) ∈ Submodule.span g.vE.integer (Set.range fun w : W => ((w : Bc) : MvPowerSeries σ K)) := by
  set MW := Submodule.span g.vE.integer (Set.range fun w : W => ((w : Bc) : MvPowerSeries σ K)) with hMW
  have hmul : MW * MW ≤ MW := by
    rw [hMW, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨w', rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨w * w', rfl⟩
  have hmm : ∀ {a b : MvPowerSeries σ K}, a ∈ MW → b ∈ MW → a * b ∈ MW :=
    fun ha hb => hmul (Submodule.mul_mem_mul ha hb)
  have h1 : (1 : MvPowerSeries σ K) ∈ MW := Submodule.subset_span ⟨1, rfl⟩
  have hCa : ∀ a : K, a ∈ A₀ → (C a : MvPowerSeries σ K) ∈ MW := by
    intro a ha
    have ha' : a ∈ Algebra.adjoin g.vE.integer (s₀ : Set K) := hs₀ ▸ ha
    refine Algebra.adjoin_induction (p := fun a _ => (C a : MvPowerSeries σ K) ∈ MW) ?_ ?_ ?_ ?_ ha'
    · intro x hx
      obtain ⟨w, hw⟩ := hs₀W x hx
      exact Submodule.subset_span ⟨w, hw⟩
    · intro c
      have : (C (algebraMap g.vE.integer K c) : MvPowerSeries σ K) = c • (1 : MvPowerSeries σ K) := by
        rw [Algebra.smul_def, mul_one, MvPowerSeries.algebraMap_apply]
      rw [this]
      exact MW.smul_mem c h1
    · intro x y _ _ hx hy
      rw [map_add]
      exact MW.add_mem hx hy
    · intro x y _ _ hx hy
      rw [map_mul]
      exact hmm hx hy
  have hx : x ∈ Subring.closure (Set.range s ∪ Y) := by rw [htop]; trivial
  refine Subring.closure_induction (p := fun (x : Bc) _ => (x : MvPowerSeries σ K) ∈ MW) ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ (⟨P, rfl⟩ | hy)
    · induction P using MvPolynomial.induction_on with
      | C a => rw [hsC]; exact hCa a a.2
      | add P P' hP hP' => rw [RingHom.map_add]; exact MW.add_mem hP hP'
      | mul_X P j hP => rw [map_mul]; exact hmm hP (Submodule.subset_span ⟨⟨_, hX j⟩, rfl⟩)
    · exact Submodule.subset_span ⟨⟨_, hY hy⟩, rfl⟩
  · exact MW.zero_mem
  · exact h1
  · intro x y _ _ hx hy
    exact MW.add_mem hx hy
  · intro x _ hx
    exact MW.neg_mem hx
  · intro x y _ _ hx hy
    exact hmm hx hy

theorem exists_sub_inclusionHom_mem {Bc : Type*} [CommRing Bc] (A₀ : Subalgebra g.vE.integer K) (f : A₀ →+* Bc) (Q : Ideal Bc) (hQ : Q.IsPrime)
    (T b : A₀) (c₀ : g.Eb) (hc₀ : c₀ ≠ 0) (hT : algebraMap g.Eb K c₀ = (T : K) * b) (hfT : f T ∈ Q)
    (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (B₁ : Subalgebra kk L.formField) (hle : B₁ ≤ L.comapSubalgebra A₀) (c : g.vE.integer) :
    ∃ r : B₁, f (algebraMap g.vE.integer A₀ c) - f (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle r) ∈ Q := by
  obtain ⟨l, hl⟩ := g.res c.1 c.2
  refine ⟨algebraMap kk B₁ l, ?_⟩
  have h1 : algebraMap g.vE.integer A₀ c =
      algebraMap g.vE.integer A₀ ⟨(c : g.Eb) - algebraMap kk g.Eb l, hl.le⟩ + Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle (algebraMap kk B₁ l) := by
    apply Subtype.ext
    show algebraMap g.Eb K (c : g.Eb) = algebraMap g.Eb K ((c : g.Eb) - algebraMap kk g.Eb l) + L.incl (algebraMap kk L.formField l)
    rw [L.compat, ← map_add, sub_add_cancel]
  rw [h1, RingHom.map_add, add_sub_cancel_right]
  exact Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.map_algebraMap_mem_of_valuation_lt_one A₀ f Q hQ T b c₀ hc₀ hT hfT _ hl

theorem exists_fraction_of_radius_mem_prime (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (A₀ : Subalgebra g.vE.integer K)
    (Bc : Subalgebra g.vE.integer (MvPowerSeries (Fin p.N) K)) (s t : MvPolynomial (Fin p.N) A₀ →+* Bc)
    (hsC : ∀ a : A₀, (s (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = C (a : K))
    (htC : ∀ a : A₀, (t (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = p.τ a)
    (hres : ∀ q : Ideal Bc, q.IsPrime → (∀ b : Bc, (b : MvPowerSeries (Fin p.N) K) = C p.T → b ∈ q) → ∀ b : Bc,
      (∃ n d, s d ∉ q ∧ s d * b - s n ∈ q) ∧ (∃ n d, t d ∉ q ∧ t d * b - t n ∈ q))
    (s₀ : Finset K) (hs₀ : Algebra.adjoin g.vE.integer (s₀ : Set K) = A₀) (Y : Set Bc)
    (htop : Subring.closure (Set.range s ∪ Y) = ⊤) (hTA : p.T ∈ A₀) (c₀ : g.Eb) (b₀ : K) (hc₀ : c₀ ≠ 0) (hb₀ : b₀ ∈ A₀)
    (hcb : algebraMap g.Eb K c₀ = p.T * b₀)
    (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (B₁ : Subalgebra kk L.formField) (hle : B₁ ≤ L.comapSubalgebra A₀) (hmod : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A₀) B₁)
    (hs₀B : ∀ x ∈ s₀, ∃ r ∈ B₁, L.incl r = x)
    (hunit : ∀ u ∈ B₁, u ≠ 0 → u ∈ L.subfieldIntegers → u⁻¹ ∈ L.subfieldIntegers → ∃ c : kk, c ≠ 0 ∧ ∃ y ∈ B₁, u = algebraMap kk L.formField c + L.formUniformizer * y)
    (T' : L.formField) (hT'B : T' ∈ B₁) (hT' : L.incl T' = p.T) (hpB : L.formUniformizer ∈ B₁) (n : ℕ) (b' : L.formField) (hb' : b' ∈ B₁)
    (hpn : L.formUniformizer ^ n = T' * b')
    (W : Subring Bc) (hYW : Y ⊆ W) (hXW : ∀ i, s (MvPolynomial.X i) ∈ W) (s₁ t₁ : MvPolynomial (Fin p.N) B₁ →+* W)
    (hs₁ : ∀ q, (s₁ q : Bc) = s (MvPolynomial.map (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle) q))
    (ht₁ : ∀ q, (t₁ q : Bc) = t (MvPolynomial.map (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle) q))
    (hlev : ∀ (w : W) (d : Fin p.N →₀ ℕ),
      ∃ r ∈ B₁, L.incl r = coeff d ((w : Bc) : MvPowerSeries (Fin p.N) K))
    (q : Ideal (W)) (hq : q.IsPrime) (hTq : s₁ (MvPolynomial.C ⟨T', hT'B⟩) ∈ q)
    (b : W) :
    (∃ n d, s₁ d ∉ q ∧ s₁ d * b - s₁ n ∈ q) ∧ (∃ n d, t₁ d ∉ q ∧ t₁ d * b - t₁ n ∈ q) := by
  let cst : B₁ →+* W := s₁.comp MvPolynomial.C
  have hcst : ∀ r : B₁, ((cst r : Bc) : MvPowerSeries (Fin p.N) K) = C (L.incl r) := by
    intro r
    show ((s₁ (MvPolynomial.C r) : Bc) : MvPowerSeries (Fin p.N) K) = _
    rw [hs₁, MvPolynomial.map_C, hsC]
    rfl
  have hspan := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.mem_span_range_subring A₀ Bc s hsC s₀ hs₀ Y htop W hYW hXW (fun x hx => by
    obtain ⟨r, hr, hrx⟩ := hs₀B x hx
    exact ⟨cst ⟨r, hr⟩, by rw [hcst, hrx]⟩)
  have hpq : cst ⟨L.formUniformizer, hpB⟩ ∈ q := by
    apply hq.mem_of_pow_mem n
    rw [← map_pow, show (⟨L.formUniformizer, hpB⟩ : B₁) ^ n = ⟨T', hT'B⟩ * ⟨b', hb'⟩ from Subtype.ext hpn, map_mul]
    exact q.mul_mem_right _ hTq
  have hu : ∀ u : B₁, (u : L.formField) ≠ 0 → (u : L.formField) ∈ L.subfieldIntegers → (u : L.formField)⁻¹ ∈ L.subfieldIntegers → cst u ∉ q := by
    intro u hu0 hu1 hui hmem
    obtain ⟨c, hc, y, hy, huy⟩ := hunit u u.2 hu0 hu1 hui
    have h1 : u = algebraMap kk B₁ c + ⟨L.formUniformizer, hpB⟩ * ⟨y, hy⟩ := Subtype.ext huy
    rw [h1, map_add, map_mul] at hmem
    have h2 : cst (algebraMap kk B₁ c) ∈ q := (q.add_mem_iff_left (q.mul_mem_right _ hpq)).mp hmem
    apply hq.ne_top
    rw [Ideal.eq_top_iff_one]
    have h3 := q.mul_mem_left (cst (algebraMap kk B₁ c⁻¹)) h2
    rwa [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one] at h3
  obtain ⟨Q, hQ, hQq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.exists_prime_comap_eq L hmod (Desingularization.SemistableReduction.LevelSubrings.subfieldIntegers_subset_comapSubalgebra L A₀) Bc W
    (fun w d => by obtain ⟨r, _, hr⟩ := hlev w d; exact ⟨r, hr⟩) hspan cst hcst q hq hu
  have hTQ : ∀ x : Bc, (x : MvPowerSeries (Fin p.N) K) = C p.T → x ∈ Q := by
    intro x hx
    have : x = W.subtype (cst ⟨T', hT'B⟩) := Subtype.ext (by
      rw [hx]
      show _ = ((cst ⟨T', hT'B⟩ : Bc) : MvPowerSeries (Fin p.N) K)
      rw [hcst, hT'])
    rw [this]
    have h4 : cst ⟨T', hT'B⟩ ∈ Q.comap W.subtype := by rw [hQq]; exact hTq
    exact h4
  have key : ∀ (r : MvPolynomial (Fin p.N) A₀ →+* Bc) (r₁ : MvPolynomial (Fin p.N) B₁ →+* W),
      (∀ P, (r₁ P : Bc) = r (MvPolynomial.map (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle) P)) → r (MvPolynomial.C ⟨p.T, hTA⟩) ∈ Q →
      (∃ n d, r d ∉ Q ∧ r d * (b : Bc) - r n ∈ Q) → ∃ n d, r₁ d ∉ q ∧ r₁ d * b - r₁ n ∈ q := by
    intro r r₁ hr₁ hrT h
    rw [← hQq]
    refine Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.exists_fraction_comap_of_sub_mem (MvPolynomial.map (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle)) W.subtype r r₁ hr₁ Q
      (Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.exists_mvPolynomial_sub_mem_ideal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle) r Q ?_) b h
    refine Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.exists_sub_mem_ideal_of_adjoin A₀ (s₀ : Set K) hs₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle) (r.comp MvPolynomial.C) Q
      (fun x hx => ?_) (fun c => ?_)
    · obtain ⟨y, hy, hyx⟩ := hs₀B x hx
      exact ⟨⟨y, hy⟩, hyx⟩
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.exists_sub_inclusionHom_mem A₀ (r.comp MvPolynomial.C) Q hQ ⟨p.T, hTA⟩ ⟨b₀, hb₀⟩ c₀ hc₀ hcb hrT L B₁ hle c
  obtain ⟨hS, hT⟩ := hres Q hQ hTQ (b : Bc)
  exact ⟨key s s₁ hs₁ (hTQ _ (hsC _)) hS, key t t₁ ht₁ (hTQ _ (by rw [htC]; exact p.expansion_radius)) hT⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift
