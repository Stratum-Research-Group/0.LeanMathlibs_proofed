import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RadiusElementsBoundingPowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace UniformizerLocalization

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {q : Ideal A} {b : A} (hb : b ∉ q) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {x : K} :
    x ∈ localizationAt A q ↔ ∃ a b : A, b ∉ q ∧ x = a / b := by
  have h1 : (1 : A) ∉ q := (Ideal.ne_top_iff_one q).1 hq.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hq.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hq.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (Algebra.subset_adjoin (Or.inl a.2)) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem not_isUnitIn_localizationAt_of_mem {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {y : A} (hy : y ∈ q) :
    ¬ IsUnitIn (localizationAt A q) (y : K) := by
  rintro ⟨-, h0, hinv⟩
  obtain ⟨a, c, hc, he⟩ := (mem_localizationAt_iff hq).1 hinv
  have hc0 := coe_ne_zero_of_not_mem hc
  have h1 : (y : K)⁻¹ * c = a := (eq_div_iff hc0).1 he
  have e : (c : K) = a * y := by
    calc (c : K) = (y : K) * ((y : K)⁻¹ * c) := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      _ = a * y := by rw [h1, mul_comm]
  have : c = a * y := Subtype.ext (by rw [e]; rfl)
  exact hc (this ▸ q.mul_mem_left a hy)

theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ localizationAt A q := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt_of_not_mem {A : Subalgebra k K} {q : Ideal A} {b : A} (hb : b ∉ q) : (b : K)⁻¹ ∈ localizationAt A q :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra k K} {q : Ideal A} {b : A} (hb : b ∉ q) : IsUnitIn (localizationAt A q) (b : K) :=
  ⟨le_localizationAt A q b.2, coe_ne_zero_of_not_mem hb, inv_mem_localizationAt_of_not_mem hb⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem one_not_mem_spanIn_of_not_isUnitIn {R : Subalgebra k K} {f : K} (hf : f ∈ R) (hne : ¬ IsUnitIn R f) :
    (1 : K) ∉ spanIn R {f} := by
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have ha' : (a : K) * f = 1 := ha
  apply hne
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact zero_ne_one ha'
  refine ⟨hf, hf0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ha']
  exact a.2

end

theorem not_isUnit_uniformizer {p : ℕ} {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing κ] [Field Kb]
    [Algebra κ Kb] (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) [Nontrivial D.S] : ¬ IsUnit D.πR := by
  rintro ⟨u, hu⟩
  have h1 : D.ι D.πR * D.ι ((u⁻¹ : D.Rˣ) : D.R) = 1 := by rw [← map_mul, ← hu, Units.mul_inv, map_one]
  rw [D.hπ] at h1
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ((u⁻¹ : D.Rˣ) : D.R))
  rw [← hs, ← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at h1
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 h1
  have htop : Ideal.span {(p : D.S), ∏ i, D.C.τ (MvPolynomial.X i) ^ D.C.α i} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have e1 : (1 : D.S) = D.C.monomial * s - w * ((p : D.S) - D.C.monomial * D.C.g) := by
      have : w * D.C.definingEquation p = D.C.monomial * s - 1 := hw
      unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation at this
      rw [this]; ring
    rw [e1]
    have hx : D.C.monomial ∈ Ideal.span {(p : D.S), ∏ i, D.C.τ (MvPolynomial.X i) ^ D.C.α i} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hp : (p : D.S) ∈ Ideal.span {(p : D.S), ∏ i, D.C.τ (MvPolynomial.X i) ^ D.C.α i} :=
      Ideal.subset_span (Set.mem_insert _ _)
    exact sub_mem (Ideal.mul_mem_right _ _ hx)
      (Ideal.mul_mem_left _ _ (sub_mem hp (Ideal.mul_mem_right _ _ hx)))
  have hH := D.C.complete.toIsHausdorff
  apply one_ne_zero (α := D.S)
  refine hH.haus' 1 (fun n => ?_)
  rw [htop, Ideal.top_pow, Submodule.top_smul]
  exact SModEq.top

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om omD : UntiltPointRel Vp Λ KV t}

theorem embedding_mem_affineRing_of_isProductDoubleChartOver (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD)
    {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ yy.tiltData.Kh kb yy.tiltData.Kb} {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback yy.FV.X yy.FV.π) yy.FV.X}
    (hPO : IsProductDoubleChartOver yy.FV yy.tiltData.T.F.G yy.tiltData.ι yy.tiltData.coord D zc) : ∀ a ∈ zc.A, yy.tiltData.ι a ∈ D.R := by
  obtain ⟨I, J, μ, e, lam, phi, h₀, -, -, -, -, -, -, ⟨B₀, hB₀, -, -, hDR⟩, -⟩ := hPO
  intro a ha
  have h1 : yy.tiltData.ι a ∈ B₀ := hB₀ ▸ Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨a, ha⟩, trivial, rfl⟩)))
  rw [hDR]
  exact Algebra.subset_adjoin (Or.inl h1)

theorem four_mul_dim_add_one_le_of_nontrivial_chartRing (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ) (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD)
    (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ yy.tiltData.Kh kb yy.tiltData.Kb} (hD : D ∈ yy.tiltData.T.ch)
    (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback yy.FV.X yy.FV.π) yy.FV.X) (hsub : ∀ a ∈ zc.A, yy.tiltData.ι a ∈ D.R)
    [Nontrivial D.S] : 4 * zc.n + 1 ≤ r₀ := by
  obtain ⟨mm, hm, hπm⟩ := Ideal.exists_le_maximal (Ideal.span {D.πR}) (by
    rw [Ne, Ideal.span_singleton_eq_top]; exact not_isUnit_uniformizer D)
  have hπ : D.πR ∈ mm := hπm (Ideal.subset_span rfl)
  obtain ⟨-, hsubX, hpullD⟩ := yy.tiltData.T.chR D hD
  have hRspec : localizationAt D.R mm ∈ spec D.R := ⟨mm, hm.isPrime, rfl⟩
  have hRX := hsubX hRspec
  have h1R : (1 : yy.tiltData.Kh) ∉ pullback yy.tiltData.T.F.X yy.tiltData.T.F.π (localizationAt D.R mm) := by
    rw [hpullD _ hRspec]
    exact one_not_mem_spanIn_of_not_isUnitIn (le_localizationAt D.R mm D.πR.2) (not_isUnitIn_localizationAt_of_mem hm.isPrime hπ)
  let φ : zc.A →+* D.R :=
    RingHom.codRestrict ((yy.tiltData.ι : KV →+* yy.tiltData.Kh).comp (zc.A.val : zc.A →+* KV)) D.R (fun a => hsub a a.2)
  have hφ : ∀ a : zc.A, ((φ a : D.R) : yy.tiltData.Kh) = yy.tiltData.ι (a : KV) := fun a => rfl
  haveI : mm.IsPrime := hm.isPrime
  have hqP : (Ideal.comap φ mm).IsPrime := Ideal.comap_isPrime φ mm
  have hR₀spec : localizationAt zc.A (Ideal.comap φ mm) ∈ spec zc.A := ⟨_, hqP, rfl⟩
  have hR₀V : localizationAt zc.A (Ideal.comap φ mm) ∈ yy.FV.X := zc.sub hR₀spec
  have hdom1 : ∀ x ∈ localizationAt zc.A (Ideal.comap φ mm), yy.tiltData.ι x ∈ localizationAt D.R mm := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hqP).1 hx
    rw [map_div₀, div_eq_mul_inv, ← hφ, ← hφ]
    exact mul_mem (le_localizationAt D.R mm (φ a).2) (inv_mem_localizationAt_of_not_mem (q := mm) (b := φ b) hb)
  have hdom2 : ∀ x ∈ nonUnitsIn (localizationAt zc.A (Ideal.comap φ mm)), yy.tiltData.ι x ∈ nonUnitsIn (localizationAt D.R mm) := by
    rintro x ⟨hx, hxU⟩
    refine ⟨hdom1 x hx, fun hU => ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hqP).1 hx
    by_cases ha : a ∈ Ideal.comap φ mm
    · apply not_isUnitIn_localizationAt_of_mem hm.isPrime (Ideal.mem_comap.1 ha)
      have hb' : IsUnitIn (localizationAt D.R mm) ((φ b : D.R) : yy.tiltData.Kh) := isUnitIn_localizationAt_of_not_mem hb
      have h2 := isUnitIn_mul hU hb'
      rwa [hφ b, map_div₀, div_mul_cancel₀ _ ((map_ne_zero _).2 (coe_ne_zero_of_not_mem hb)), ← hφ] at h2
    · apply hxU
      refine ⟨(mem_localizationAt_iff hqP).2 ⟨a, b, hb, rfl⟩, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb), ?_⟩
      rw [inv_div]
      exact (mem_localizationAt_iff hqP).2 ⟨b, a, ha, rfl⟩
  have h9 := yy.tiltData.clauses.2.2.2.2.2.2.2.2.1 _ hRX _ hR₀V hdom1 hdom2
  have h1R₀ : (1 : KV) ∉ pullback yy.FV.X yy.FV.π (localizationAt zc.A (Ideal.comap φ mm)) := fun h =>
    h1R (by rw [h9]; exact Submodule.subset_span ⟨1, h, map_one _⟩)
  have h1F : (1 : KV) ∉ pullback F.X F.π (localizationAt zc.A (Ideal.comap φ mm)) := fun h => h1R₀
    (Submodule.subset_span ⟨localizationAt zc.A (Ideal.comap φ mm), hR₀V, ⟨le_rfl, fun _ h' => h'⟩,
      (Set.ext_iff.1 (congrFun yy.FV_π _) 1).2 h⟩)
  obtain ⟨hred, -, -, -, -, -, -, hWin, -⟩ := hstd
  obtain ⟨e, s, φ', hB⟩ := hred
  have hp : (p : KV) ≠ 0 := fun h => hB.p_ne_zero
    (FaithfulSMul.algebraMap_injective Λ KV (by rw [map_natCast, map_zero]; exact h))
  have hδ := hRk p kb red e m s t φ' hB KV hp (pullback yy.FV.X yy.FV.π) yy.FV.X zc _ hR₀spec h1R₀
  exact hWin.2.2.2.2.2.2.2 _ ((Set.ext_iff.1 yy.FV_X _).1 hR₀V) h1F zc.n hδ

end

end UniformizerLocalization

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
