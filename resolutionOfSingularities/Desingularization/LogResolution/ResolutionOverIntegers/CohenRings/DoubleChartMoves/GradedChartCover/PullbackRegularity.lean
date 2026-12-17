import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.DefiningEquationQuotientDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.HomogeneousCoefficients
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'} (D : GradedChartAtPoint p F₀ X' V R)

theorem closure_range_union_range_var_eq_top :
    Subfield.closure (Set.range (fun a : D.cB.A => algebraMap K K' (a : K)) ∪ Set.range X'.v) = ⊤ := by
  set s0 := Set.range (fun a : D.cB.A => algebraMap K K' (a : K)) ∪ Set.range X'.v
  have hK : ∀ c : K, algebraMap K K' c ∈ Subfield.closure s0 := by
    intro c
    obtain ⟨a, ha, b, hb, -, rfl⟩ := D.cB.chart.2.1 c
    rw [map_div₀]
    exact Subfield.div_mem _ (Subfield.subset_closure (Or.inl ⟨⟨a, ha⟩, rfl⟩))
      (Subfield.subset_closure (Or.inl ⟨⟨b, hb⟩, rfl⟩))
  let F' : IntermediateField K K' := (Subfield.closure s0).toIntermediateField hK
  have hle : IntermediateField.adjoin K (Set.range X'.v) ≤ F' :=
    IntermediateField.adjoin_le_iff.mpr (fun x hx => Subfield.subset_closure (Or.inr hx))
  rw [X'.gen] at hle
  exact eq_top_iff.mpr (fun x _ => hle (show x ∈ (⊤ : IntermediateField K K') from trivial))

variable {N : ℕ} {S₁ : Type u} [CommRing S₁] (G₀ : NaturalPolydiscAlgebra p D.B N S₁)
  (𝒢₁ : GradedModPowers S₁ (Ideal.span {(p : S₁), G₀.ι₁ D.c.C.monomial}) l)
  [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) 1))]
  (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) 1)))

structure PullbackRegularity : Prop where
  tB : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a → T (algebraMap K K' (a : K)) = toFractionRingAway G₀ 1 (G₀.ψ sB)
  tv : ∀ a, T (X'.v a) = toFractionRingAway G₀ 1 (G₀.ι₁ (D.B.v a))
  regA : ∀ h ∈ D.c.A, ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime],
    ∃ w z : S₁, ZeroSection.zeroSectionModMonomial G₀ w ∉ u ∧ T h * toFractionRingAway G₀ 1 w = toFractionRingAway G₀ 1 z
  ne : ∀ i ∈ D.c.C.xs, toFractionRingAway G₀ 1 (G₀.ι₁ (D.c.C.coord i)) ≠ 0
  regU : ∀ i ∈ D.c.C.xs, ∀ (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime], ∃ w z : S₁,
    ZeroSection.zeroSectionModMonomial G₀ w ∉ u ∧ ZeroSection.zeroSectionModMonomial G₀ z = ZeroSection.zeroSectionModMonomial G₀ w ∧
      T ((D.c.xA i : D.c.A) : K') * (toFractionRingAway G₀ 1 (G₀.ι₁ (D.c.C.coord i)))⁻¹ * toFractionRingAway G₀ 1 w = toFractionRingAway G₀ 1 z

set_option maxHeartbeats 800000 in
theorem exists_homogeneous_hasPowDenominator (H : PullbackRegularity D G₀ T) (hv : ∀ a, D.B.v a ∈ D.𝒢.𝒜 (Pi.single a 1))
    (hι : ∀ l' s, s ∈ D.𝒢.𝒜 l' → G₀.ι₁ s ∈ 𝒢₁.𝒜 l') (hb : ∀ i, G₀.bv i ∈ 𝒢₁.𝒜 0) (hψ : ∀ sB, G₀.ψ sB ∈ 𝒢₁.𝒜 0)
    (hFF : G₀.FFn ∈ 𝒢₁.𝒜 0) :
    ∃ g ∈ 𝒢₁.𝒜 0, ZeroSection.zeroSectionModMonomial G₀ g = 1 ∧ (∀ h ∈ D.c.A, HasPowDenominator G₀ 1 g (T h)) ∧
      (∀ d, ∀ h ∈ D.c.A, h ∈ X'.F.G.pc d → ∃ z ∈ 𝒢₁.𝒜 d, ∃ k : ℕ, T h * toFractionRingAway G₀ 1 g ^ k = toFractionRingAway G₀ 1 z) ∧
      ∀ i ∈ D.c.C.xs, (∃ z ∈ 𝒢₁.𝒜 0, ∃ k : ℕ, T ((D.c.xA i : D.c.A) : K') * (toFractionRingAway G₀ 1 (G₀.ι₁ (D.c.C.coord i)))⁻¹ *
        toFractionRingAway G₀ 1 g ^ k = toFractionRingAway G₀ 1 z) ∧
        T ((D.c.xA i : D.c.A) : K') * (toFractionRingAway G₀ 1 (G₀.ι₁ (D.c.C.coord i)))⁻¹ ≠ 0 ∧
        HasPowDenominator G₀ 1 g (T ((D.c.xA i : D.c.A) : K') * (toFractionRingAway G₀ 1 (G₀.ι₁ (D.c.C.coord i)))⁻¹)⁻¹ := by
  classical
  have := isDomain_chartRing_quotient_span_definingEquation D
  have := G₀.complete
  haveI := gradedMonoid_homogeneous 𝒢₁
  obtain ⟨Kc⟩ := nonempty_homogeneousComponents 𝒢₁
  have hker : ∀ x, toFractionRingAway G₀ 1 x = 0 → ∀ c, toFractionRingAway G₀ 1 (Kc.cp c x) = 0 := fun x hx c => by
    obtain ⟨k, hk⟩ := (toFractionRingAway_eq_zero_iff G₀ 1 x).1 hx
    rw [one_pow, one_mul] at hk
    exact (toFractionRingAway_eq_zero_iff G₀ 1 _).2 ⟨0, by simpa using Kc.component_mem_span_of_forall_mem_zero (by rintro _ rfl; exact hFF) hk c⟩
  have hkere : ∀ x, ZeroSection.zeroSectionModMonomial G₀ x = 0 → ZeroSection.zeroSectionModMonomial G₀ (Kc.cp 0 x) = 0 := fun x hx => by
    have h1 := Kc.component_mem_span_of_forall_mem_zero (by rintro _ (rfl | ⟨i, rfl⟩); exacts [hι _ _ D.𝒢.equation_mem_zero, hb i]) (mem_span_of_zeroSectionModMonomial_eq_zero G₀ hx) 0
    refine (Ideal.span_le.2 ?_ : _ ≤ RingHom.ker (ZeroSection.zeroSectionModMonomial G₀)) h1
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact (ZeroSection.zeroSectionModMonomial_chartMap G₀ _).trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
    · exact ZeroSection.zeroSectionModMonomial_polydiscVar G₀ i
  have hsurj : Function.Surjective (ZeroSection.zeroSectionModMonomial G₀) := fun q => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨G₀.ι₁ s, ZeroSection.zeroSectionModMonomial_chartMap G₀ s⟩
  have hgr : ∀ d h, h ∈ X'.F.G.pc d → IsHomogeneousFraction 𝒢₁.𝒜 (toFractionRingAway G₀ 1) d (T h) := fun d h hh => by
    refine isHomogeneousFraction_of_mem X'.F.G.mul X'.F.G.one X'.F.G.indep (fun y hy => ?_) (closure_range_union_range_var_eq_top D) hh
    rcases hy with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨sB, hs⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι a)
      exact ⟨0, X'.deg0 _, by rw [H.tB a sB hs]; exact IsHomogeneousFraction.of_mem (hψ sB)⟩
    · exact ⟨_, X'.degv a, by rw [H.tv a]; exact IsHomogeneousFraction.of_mem (hι _ _ (hv a))⟩
  let P := fun X => ∃ f ∈ 𝒢₁.𝒜 0, ZeroSection.zeroSectionModMonomial G₀ f = 1 ∧ HasPowDenominator G₀ 1 f X
  have of1 : ∀ {X}, (∃ f ∈ 𝒢₁.𝒜 0, ZeroSection.zeroSectionModMonomial G₀ f = 1 ∧ ∃ z, X * toFractionRingAway G₀ 1 f = toFractionRingAway G₀ 1 z) → P X :=
    fun ⟨f, h1, h2, z, h3⟩ => ⟨f, h1, h2, z, 1, by rw [pow_one, h3]⟩
  have comb : ∀ s : Finset _, (∀ X ∈ s, P X) →
      ∃ f ∈ 𝒢₁.𝒜 0, ZeroSection.zeroSectionModMonomial G₀ f = 1 ∧ ∀ X ∈ s, HasPowDenominator G₀ 1 f X := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨1, SetLike.GradedOne.one_mem, map_one _, by simp⟩
    | insert a s _ ih =>
      intro h
      obtain ⟨f, hf, hfe, hfs⟩ := ih fun X hX => h X (Finset.mem_insert_of_mem hX)
      obtain ⟨f', hf', hfe', hfa⟩ := h a (Finset.mem_insert_self _ _)
      refine ⟨f * f', by simpa using SetLike.mul_mem_graded hf hf',
        by rw [map_mul, hfe, hfe', one_mul], fun X hX => ?_⟩
      rcases Finset.mem_insert.mp hX with rfl | hX
      · rw [mul_comm]; exact hfa.mul_right f
      · exact (hfs X hX).mul_right f'
  have hA : ∀ h ∈ D.c.A, P (T h) := fun h hh => by
    refine Submodule.iSup_induction (fun l => X'.F.G.pc l ⊓ Subalgebra.toSubmodule D.c.A)
      (motive := fun x => P (T x))
      (D.inv (show h ∈ Subalgebra.toSubmodule D.c.A from hh)) (fun d x hx => ?_) ?_ fun x y hx hy => ?_
    · exact of1 (exists_weight_zero_denominator_eq_one Kc hker _ hsurj hkere (hgr d x hx.1) (H.regA x hx.2))
    · exact ⟨1, SetLike.GradedOne.one_mem, map_one _, 0, 0, by simp⟩
    · obtain ⟨f, h1, h2, h3⟩ := comb {T x, T y} (by simpa using ⟨hx, hy⟩)
      exact ⟨f, h1, h2, by rw [map_add]; exact (h3 _ (by simp)).add (h3 _ (by simp))⟩
  let U := fun i => T ((D.c.xA i : D.c.A) : K') * (toFractionRingAway G₀ 1 (G₀.ι₁ (D.c.C.coord i)))⁻¹
  have hUH : ∀ i ∈ D.c.C.xs, IsHomogeneousFraction 𝒢₁.𝒜 (toFractionRingAway G₀ 1) 0 (U i) := fun i hi => by
    have := (hgr _ _ (D.hwt i hi)).mul ((IsHomogeneousFraction.of_mem (hι _ _ (D.𝒢.ht i))).inv (H.ne i hi))
    rwa [add_neg_cancel] at this
  have hU0 : ∀ i ∈ D.c.C.xs, U i ≠ 0 := fun i hi h0 => by
    obtain ⟨w, z, h1, h2, h3⟩ := H.regU i hi ⊥
    change U i * _ = _ at h3
    rw [h0, zero_mul] at h3
    exact h1 (h2 ▸ zeroSectionModMonomial_eq_zero_of_toFractionRingAway_eq_zero G₀ 1 (map_one _) z h3.symm)
  have hU : ∀ i ∈ D.c.C.xs, P (U i) ∧ P (U i)⁻¹ := fun i hi =>
    ⟨of1 (exists_weight_zero_denominator_eq_one Kc hker _ hsurj hkere (hUH i hi) fun u _ => by
        obtain ⟨w, z, h1, -, h3⟩ := H.regU i hi u; exact ⟨w, z, h1, h3⟩),
      of1 (exists_weight_zero_denominator_eq_one Kc hker _ hsurj hkere ((hUH i hi).inv (hU0 i hi)) fun u _ => by
        obtain ⟨w, z, h1, h2, h3⟩ := H.regU i hi u
        exact ⟨z, w, h2 ▸ h1, by rw [← h3, ← mul_assoc, inv_mul_cancel₀ (hU0 i hi), one_mul]⟩)⟩
  obtain ⟨s, hs⟩ := D.c.chart.1
  obtain ⟨g, hg0, hge, hg⟩ := comb (s.image T ∪ (D.c.C.xs.image U ∪ D.c.C.xs.image fun i => (U i)⁻¹)) (by
    simp only [Finset.mem_union, Finset.mem_image]
    rintro _ (⟨h, hh, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    exacts [hA h (hs ▸ Algebra.subset_adjoin hh), (hU i hi).1, (hU i hi).2])
  have hgA : ∀ h ∈ D.c.A, HasPowDenominator G₀ 1 g (T h) := fun h hh => by
    rw [← hs] at hh
    induction hh using Algebra.adjoin_induction with
    | mem x hx => exact hg _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    | algebraMap c =>
      obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι (algebraMap Λ _ c))
      rw [IsScalarTower.algebraMap_apply Λ K K',
        show algebraMap Λ K c = ((algebraMap Λ D.cB.A c : D.cB.A) : K) from rfl,
        H.tB _ sB hsB]
      exact HasPowDenominator.toFractionRingAway _ _
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
  have ext : ∀ {d X}, IsHomogeneousFraction 𝒢₁.𝒜 (toFractionRingAway G₀ 1) d X → HasPowDenominator G₀ 1 g X →
      ∃ z ∈ 𝒢₁.𝒜 d, ∃ k : ℕ, X * toFractionRingAway G₀ 1 g ^ k = toFractionRingAway G₀ 1 z := fun {d X} h1 ⟨z, k, h2⟩ => by
    have := mul_component_zero_eq_component_of_mul_eq Kc hker h1 (w := g ^ k) (z := z) (by rw [map_pow]; exact h2)
    rw [Kc.same 0 _ (by simpa using SetLike.pow_mem_graded k hg0), map_pow] at this
    exact ⟨_, Kc.mem _ _, k, this⟩
  exact ⟨g, hg0, hge, hgA, fun d h hh hd => ext (hgr d h hd) (hgA h hh), fun i hi =>
    ⟨ext (hUH i hi) (hg _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))),
      hU0 i hi,
      hg _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun i => (U i)⁻¹) hi)))⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
