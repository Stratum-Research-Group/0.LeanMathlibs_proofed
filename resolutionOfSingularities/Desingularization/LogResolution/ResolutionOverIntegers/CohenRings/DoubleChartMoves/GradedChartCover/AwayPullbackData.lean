import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.PullbackRegularity
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'} (D : GradedChartAtPoint p F₀ X' V R)
  {N : ℕ} {S₁ : Type u} [CommRing S₁] (G₀ : NaturalPolydiscAlgebra p D.B N S₁)

theorem eq_toQuotient_of_eq_on_base_and_var [IsNoetherianRing Λ] (ε : D.c.A →+* D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})
    (h : ∀ a : D.c.A, (a : K') ∈ Set.range (fun a : D.cB.A => algebraMap K K' (a : K)) ∪ Set.range X'.v →
      ε a = D.c.fch.ι a) (a : D.c.A) : ε a = D.c.fch.ι a := by
  have := isDomain_chartRing_quotient_span_definingEquation D
  have : Nontrivial D.c.S := (Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p})).domain_nontrivial
  have key : ∀ x ∈ Subring.closure (Set.range (fun a : D.cB.A => algebraMap K K' (a : K)) ∪ Set.range X'.v),
      ∃ a : D.c.A, (a : K') = x ∧ ε a = D.c.fch.ι a := fun x hx => by
    induction hx using Subring.closure_induction with
    | mem x hx =>
      have : ∃ a : D.c.A, (a : K') = x := by
        rcases hx with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · obtain ⟨sB, hs⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι b)
          exact (D.hΦ b sB hs).imp fun _ h => h.1
        · exact (D.hv b).imp fun _ h => h.1
      obtain ⟨a, rfl⟩ := this
      exact ⟨a, rfl, h a hx⟩
    | zero => exact ⟨0, rfl, by simp⟩
    | one => exact ⟨1, rfl, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl, ha⟩ := hx; obtain ⟨b, rfl, hb⟩ := hy; exact ⟨a + b, rfl, by simp [ha, hb]⟩
    | neg x _ hx => obtain ⟨a, rfl, ha⟩ := hx; exact ⟨-a, rfl, by simp [ha]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl, ha⟩ := hx; obtain ⟨b, rfl, hb⟩ := hy; exact ⟨a * b, rfl, by simp [ha, hb]⟩
  by_cases h0 : a = 0
  · simp [h0]
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.mp (closure_range_union_range_var_eq_top D ▸ Subfield.mem_top (a : K'))
  obtain ⟨y, rfl, hy'⟩ := key y hy
  obtain ⟨z, rfl, hz'⟩ := key z hz
  have hz0 : z ≠ 0 := by rintro rfl; exact h0 (Subtype.ext (by simpa using hyz.symm))
  have e : a * z = y := Subtype.ext (by
    rw [Subalgebra.coe_mul, ← hyz, div_mul_cancel₀ _ (fun h => hz0 (Subtype.ext h))])
  refine mul_right_cancel₀ (fun h => hz0 (ZeroSectionFraction.toQuotient_injective D.c (h.trans (map_zero _).symm))) ?_
  rw [← map_mul, e, ← hy', ← e, map_mul, hz']

theorem exists_ringHom_lift_of_forall_mem_range {A B L : Type*} [CommRing A] [CommRing B] [CommRing L] (j : B →+* L) (hj : Function.Injective j)
    (f : A →+* L) (h : ∀ a, ∃ b, j b = f a) : ∃ t : A →+* B, ∀ a, j (t a) = f a := by
  choose t ht using h
  exact ⟨{ toFun := t, map_one' := hj (by simp [ht]), map_mul' := fun a b => hj (by simp [ht]),
           map_zero' := hj (by simp [ht]), map_add' := fun a b => hj (by simp [ht]) }, ht⟩

structure AwayPullbackData (𝒢₁ : GradedModPowers S₁ (Ideal.span {(p : S₁), G₀.ι₁ D.c.C.monomial}) l) (g : S₁) {W : Type u} [CommRing W]
    (a : S₁ →+* W) (tA : D.c.A →+* W) (u0 : Fin D.c.n → W) : Prop where
  unit : ∀ i ∈ D.c.C.xs, IsUnit (u0 i)
  tx : ∀ i ∈ D.c.C.xs, tA (D.c.xA i) = a (G₀.ι₁ (D.c.C.coord i)) * u0 i
  tB : ∀ (b : D.cB.A) sB (a' : D.c.A), Ideal.Quotient.mk _ sB = D.cB.fch.ι b → (a' : K') = algebraMap K K' (b : K) →
    tA a' = a (G₀.ψ sB)
  tv : ∀ b (a' : D.c.A), (a' : K') = X'.v b → tA a' = a (G₀.ι₁ (D.B.v b))
  gr : ∀ d (x : D.c.A), (x : K') ∈ X'.F.G.pc d → ∃ z ∈ 𝒢₁.𝒜 d, ∃ k : ℕ, tA x * a g ^ k = a z
  gu : ∀ i ∈ D.c.C.xs, ∃ z ∈ 𝒢₁.𝒜 0, ∃ k : ℕ, u0 i * a g ^ k = a z
  eu : ∀ i ∈ D.c.C.xs, ∃ w z, ZeroSection.zeroSectionModMonomial G₀ w ∉ (⊥ : Ideal _) ∧ ZeroSection.zeroSectionModMonomial G₀ z = ZeroSection.zeroSectionModMonomial G₀ w ∧ u0 i * a w = a z

theorem AwayPullbackData.map {𝒢₁ g} {W W' : Type u} [CommRing W] [CommRing W'] {a : S₁ →+* W} {tA u0}
    (h : AwayPullbackData D G₀ 𝒢₁ g a tA u0) (f : W →+* W') : AwayPullbackData D G₀ 𝒢₁ g (f.comp a) (f.comp tA) fun i => f (u0 i) where
  unit i hi := (h.unit i hi).map f
  tx i hi := by simp [h.tx i hi]
  tB b sB a' h1 h2 := congrArg f (h.tB b sB a' h1 h2)
  tv b a' h1 := congrArg f (h.tv b a' h1)
  gr d x hx := by obtain ⟨z, hz, k, hk⟩ := h.gr d x hx; exact ⟨z, hz, k, by simpa using congrArg f hk⟩
  gu i hi := by obtain ⟨z, hz, k, hk⟩ := h.gu i hi; exact ⟨z, hz, k, by simpa using congrArg f hk⟩
  eu i hi := by obtain ⟨w, z, h1, h2, h3⟩ := h.eu i hi; exact ⟨w, z, h1, h2, by simpa using congrArg f h3⟩

theorem exists_awayPullbackData_of_injective {𝒢₁ : GradedModPowers S₁ (Ideal.span {(p : S₁), G₀.ι₁ D.c.C.monomial}) l} {g : S₁} {W L : Type u} [CommRing W]
    [Field L] (a : S₁ →+* W) (j : W →+* L) (ιo : S₁ →+* L) (T : K' →+* L) (hj : Function.Injective j)
    (hjm : ∀ z, j (a z) = ιo z) (pre : ∀ (X : L) z (k : ℕ), X * ιo g ^ k = ιo z → ∃ w, j w = X)
    (hgA : ∀ h ∈ D.c.A, ∃ z, ∃ k : ℕ, T h * ιo g ^ k = ιo z)
    (hgr : ∀ d, ∀ h ∈ D.c.A, h ∈ X'.F.G.pc d → ∃ z ∈ 𝒢₁.𝒜 d, ∃ k : ℕ, T h * ιo g ^ k = ιo z)
    (hgU : ∀ i ∈ D.c.C.xs, (∃ z ∈ 𝒢₁.𝒜 0, ∃ k : ℕ, T ((D.c.xA i : D.c.A) : K') * (ιo (G₀.ι₁ (D.c.C.coord i)))⁻¹ *
        ιo g ^ k = ιo z) ∧ T ((D.c.xA i : D.c.A) : K') * (ιo (G₀.ι₁ (D.c.C.coord i)))⁻¹ ≠ 0 ∧
        ∃ z, ∃ k : ℕ, (T ((D.c.xA i : D.c.A) : K') * (ιo (G₀.ι₁ (D.c.C.coord i)))⁻¹)⁻¹ * ιo g ^ k = ιo z)
    (tB : ∀ (b : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι b → T (algebraMap K K' (b : K)) = ιo (G₀.ψ sB))
    (tv : ∀ b, T (X'.v b) = ιo (G₀.ι₁ (D.B.v b))) (ne : ∀ i ∈ D.c.C.xs, ιo (G₀.ι₁ (D.c.C.coord i)) ≠ 0)
    (regU : ∀ i ∈ D.c.C.xs, ∃ w z : S₁, ZeroSection.zeroSectionModMonomial G₀ w ∉ (⊥ : Ideal _) ∧ ZeroSection.zeroSectionModMonomial G₀ z = ZeroSection.zeroSectionModMonomial G₀ w ∧
      T ((D.c.xA i : D.c.A) : K') * (ιo (G₀.ι₁ (D.c.C.coord i)))⁻¹ * ιo w = ιo z) :
    ∃ (tA : D.c.A →+* W) (u0 : Fin D.c.n → W), AwayPullbackData D G₀ 𝒢₁ g a tA u0 := by
  obtain ⟨tA, htA⟩ := exists_ringHom_lift_of_forall_mem_range j hj (T.comp D.c.A.val.toRingHom) fun x => by
    obtain ⟨z, k, h⟩ := hgA x x.2; exact pre _ z k h
  replace htA : ∀ x : D.c.A, j (tA x) = T x := htA
  have hU : ∀ i, ∃ u, i ∈ D.c.C.xs → IsUnit u ∧
      j u = T ((D.c.xA i : D.c.A) : K') * (ιo (G₀.ι₁ (D.c.C.coord i)))⁻¹ := fun i => by
    by_cases hi : i ∈ D.c.C.xs
    · obtain ⟨⟨z, -, k, h⟩, h0, z', k', h2⟩ := hgU i hi
      obtain ⟨u, hu⟩ := pre _ z k h
      obtain ⟨u', hu'⟩ := pre _ z' k' h2
      exact ⟨u, fun _ => ⟨IsUnit.of_mul_eq_one u' (hj (by rw [map_mul, hu, hu', mul_inv_cancel₀ h0, map_one j])), hu⟩⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose u0 hu0 using hU
  refine ⟨tA, u0, fun i hi => (hu0 i hi).1, fun i hi => hj ?_, fun b sB a' h1 h2 => hj ?_, fun b a' h => hj ?_,
    fun d x hx => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [htA, map_mul, hjm, (hu0 i hi).2, mul_left_comm, mul_inv_cancel₀ (ne i hi), mul_one]
  · rw [htA, hjm, h2, tB b sB h1]
  · rw [htA, hjm, h, tv]
  · obtain ⟨z, hz, k, hk⟩ := hgr d x x.2 hx
    exact ⟨z, hz, k, hj (by rw [map_mul, map_pow, htA, hjm, hjm, hk])⟩
  · obtain ⟨⟨z, hz, k, hk⟩, -⟩ := hgU i hi
    exact ⟨z, hz, k, hj (by rw [map_mul, map_pow, (hu0 i hi).2, hjm, hjm, hk])⟩
  · obtain ⟨w, z, h1, h2, h3⟩ := regU i hi
    exact ⟨w, z, h1, h2, hj (by rw [map_mul, (hu0 i hi).2, hjm, hjm, h3])⟩

variable (𝒢₁ : GradedModPowers S₁ (Ideal.span {(p : S₁), G₀.ι₁ D.c.C.monomial}) l)
  [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) 1))]
  (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) 1)))

theorem exists_awayPullbackData (H : PullbackRegularity D G₀ T) (hv : ∀ a, D.B.v a ∈ D.𝒢.𝒜 (Pi.single a 1))
    (hι : ∀ l' s, s ∈ D.𝒢.𝒜 l' → G₀.ι₁ s ∈ 𝒢₁.𝒜 l') (hb : ∀ i, G₀.bv i ∈ 𝒢₁.𝒜 0) (hψ : ∀ sB, G₀.ψ sB ∈ 𝒢₁.𝒜 0)
    (hFF : G₀.FFn ∈ 𝒢₁.𝒜 0) : ∃ g ∈ 𝒢₁.𝒜 0, ZeroSection.zeroSectionModMonomial G₀ g = 1 ∧
      ∃ (tA : D.c.A →+* Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g))
        (u0 : Fin D.c.n → Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g)),
        AwayPullbackData D G₀ 𝒢₁ g ((algebraMap (S₁ ⧸ Ideal.span {G₀.FFn}) _).comp (Ideal.Quotient.mk _)) tA u0 := by
  obtain ⟨g, hg0, hge, hgA, hgr, hgU⟩ := exists_homogeneous_hasPowDenominator D G₀ 𝒢₁ T H hv hι hb hψ hFF
  have hgι : toFractionRingAway G₀ 1 g ≠ 0 := fun h => by
    have := isDomain_chartRing_quotient_span_definingEquation D
    exact one_ne_zero (hge.symm.trans (zeroSectionModMonomial_eq_zero_of_toFractionRingAway_eq_zero G₀ 1 (map_one _) g h))
  have := isDomain_chartRing_quotient_span_definingEquation D
  exact ⟨g, hg0, hge, exists_awayPullbackData_of_injective D G₀ _ (awayLiftToFractionRing G₀ 1 g hgι) (toFractionRingAway G₀ 1) T (awayLiftToFractionRing_injective G₀ 1 g hgι ⟨g, (one_mul g).symm⟩)
    (awayLiftToFractionRing_algebraMap_mk G₀ 1 g hgι) (fun _ _ _ h => (exists_awayLiftToFractionRing_eq G₀ 1 g hgι h).imp fun _ h => h.1) hgA hgr hgU H.tB H.tv H.ne
    fun i hi => H.regU i hi ⊥⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
