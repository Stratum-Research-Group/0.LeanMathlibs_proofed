import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeTorusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogRegularBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.EquivariantDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.EquivariantDescent
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

namespace BaseRestriction
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mtΛ : ℕ} {tΛ : Fin mtΛ → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BaseRestriction.mem_comapBase_iff {R : Subalgebra k K''} {f : K'} : f ∈ comapBase (K := K') R ↔ algebraMap K' K'' f ∈ R := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BaseRestriction.eta_algebraMap_eq_iff_of_over (hCy : UntiltFieldIsValued V) {P'' : UntiltPoint V k K'' tΛ} {P : UntiltPoint V k K' tΛ} (hO : UntiltPointLiesOver P'' P) (f : K') (h : f ∈ P.R)
    (h'' : algebraMap K' K'' f ∈ P''.R) (a : WittVector p O) :
    P''.η ⟨_, h''⟩ = algebraMap (UntiltRing V P''.ξ) (UntiltField V P''.ξ) (Ideal.Quotient.mk _ a) ↔
      P.η ⟨f, h⟩ = algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ a) := by
  have e := hO.2 f h h'' a
  have z1 := (hCy P''.ξ P''.dist).2.2.2.2.1
  have z2 := (hCy P.ξ P.dist).2.2.2.2.1
  constructor
  · intro hh
    have h0 : untiltFieldNorm V P''.ξ (P''.η ⟨_, h''⟩ - algebraMap (UntiltRing V P''.ξ) (UntiltField V P''.ξ) (Ideal.Quotient.mk _ a)) = 0 := by
      rw [hh, sub_self]; exact (z1 0).2 rfl
    rw [e] at h0
    exact sub_eq_zero.1 ((z2 _).1 h0)
  · intro hh
    have h0 : untiltFieldNorm V P.ξ (P.η ⟨f, h⟩ - algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ a)) = 0 := by
      rw [hh, sub_self]; exact (z2 0).2 rfl
    rw [← e] at h0
    exact sub_eq_zero.1 ((z1 _).1 h0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BaseRestriction.algebraMap_mem_iff_of_over {P'' : UntiltPoint V k K'' tΛ} {P : UntiltPoint V k K' tΛ} (hO : UntiltPointLiesOver P'' P) {f : K'} :
    algebraMap K' K'' f ∈ P''.R ↔ f ∈ P.R := by
  rw [← hO.1]; exact Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BaseRestriction.v_algebraMap_eq_of_over {P'' : UntiltPoint V k K'' tΛ} {P : UntiltPoint V k K' tΛ} (hO : UntiltPointLiesOver P'' P) (f : K') :
    P''.seminorm (algebraMap K' K'' f) = P.seminorm f := by
  unfold UntiltPoint.seminorm
  by_cases h : f ∈ P.R
  · have h'' : algebraMap K' K'' f ∈ P''.R := (algebraMap_mem_iff_of_over hO).2 h
    rw [dif_pos h'', dif_pos h]
    have e := hO.2 f h h'' 0
    simp only [map_zero, sub_zero] at e
    rw [e]
  · have h'' : algebraMap K' K'' f ∉ P''.R := fun h' => h ((algebraMap_mem_iff_of_over hO).1 h')
    rw [dif_neg h'', dif_neg h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BaseRestriction.isUnitIn_comapBase_iff {R : Subalgebra k K''} {f : K'} : IsUnitIn (comapBase (K := K') R) f ↔ IsUnitIn R (algebraMap K' K'' f) := by
  simp only [IsUnitIn, mem_comapBase_iff, map_inv₀, ne_eq, map_eq_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BaseRestriction.isCenter_comapBase {P'' : UntiltPoint V k K'' tΛ} {P : UntiltPoint V k K' tΛ} (hO : UntiltPointLiesOver P'' P) {R : Subalgebra k K''}
    (hc : IsCenter P'' R) : IsCenter P (comapBase (K := K') R) := by
  refine ⟨fun f hf => (algebraMap_mem_iff_of_over hO).1 (hc.1 hf), fun f hf => ?_⟩
  rw [← v_algebraMap_eq_of_over hO f, isUnitIn_comapBase_iff]
  exact hc.2 _ hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BaseRestriction.sameGeomCenter_comapBase (hCy : UntiltFieldIsValued V) {P'' Q'' : UntiltPoint V k K'' tΛ} {P Q : UntiltPoint V k K' tΛ} (hOP : UntiltPointLiesOver P'' P)
    (hOQ : UntiltPointLiesOver Q'' Q) {R : Subalgebra k K''} (hs : HasSameGeometricCenter P'' Q'' R) :
    HasSameGeometricCenter P Q (comapBase (K := K') R) := by
  refine ⟨isCenter_comapBase hOP hs.1, isCenter_comapBase hOQ hs.2.1, fun f hP hQ hf a ha => ?_⟩
  have hP'' := (algebraMap_mem_iff_of_over hOP).2 hP
  have hQ'' := (algebraMap_mem_iff_of_over hOQ).2 hQ
  have := hs.2.2 (algebraMap K' K'' f) hP'' hQ'' hf a ((eta_algebraMap_eq_iff_of_over hCy hOP f hP hP'' a).2 ha.symm).symm
  rw [← hOQ.2 f hQ hQ'' a]
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BaseRestriction.isTiltAt_algebraMap_of_over (hCy : UntiltFieldIsValued V) {P'' : UntiltPoint V k K'' tΛ} {P : UntiltPoint V k K' tΛ} (hO : UntiltPointLiesOver P'' P) {x : K'} {c : O}
    (h : IsTiltAt P x c) : IsTiltAt P'' (algebraMap K' K'' x) c := by
  obtain ⟨hx, he⟩ := h
  exact ⟨(algebraMap_mem_iff_of_over hO).2 hx, (eta_algebraMap_eq_iff_of_over hCy hO x hx _ _).2 he⟩

section
variable {K : Type u} [Field K] [Algebra k K] [Algebra K K'] [Algebra K K''] [IsScalarTower k K K']
  [IsScalarTower k K K''] [IsScalarTower K K' K'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BaseRestriction.isLiftOf_of_over (hCy : UntiltFieldIsValued V) {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {P'' : UntiltPoint V k K'' tΛ}
    {P : UntiltPoint V k K' tΛ} (hO : UntiltPointLiesOver P'' P) {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hl : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) : IsChartLift c (IsScalarTower.toAlgHom k K K'') P'' j τ := by
  have hι : ∀ a : K, IsScalarTower.toAlgHom k K K'' a = algebraMap K' K'' (IsScalarTower.toAlgHom k K K' a) := by
    intro a; simp [IsScalarTower.algebraMap_apply K K' K'']
  refine ⟨fun a ha => ?_, hl.2.1, ?_⟩
  · obtain ⟨h1, h2⟩ := hl.1 a ha
    rw [hι]
    exact ⟨(algebraMap_mem_iff_of_over hO).2 h1, by rw [v_algebraMap_eq_of_over hO]; exact h2⟩
  · intro a s hs
    obtain ⟨h, he⟩ := hl.2.2 a s hs
    have h'' := (algebraMap_mem_iff_of_over hO).2 h
    refine ⟨(hι _) ▸ h'', ?_⟩
    rw [show (⟨_, (hι _) ▸ h''⟩ : P''.R) = ⟨_, h''⟩ from Subtype.ext (hι _)]
    exact ((eta_algebraMap_eq_iff_of_over hCy hO _ h h'' _).2 he.symm).symm
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BaseRestriction.spanIn_subset_rad {R : Subalgebra k K''} {S : Set K''} {m : K''} (hm : m ∈ R)
    (hS : ∀ s ∈ S, s ∈ R ∧ ∃ n : ℕ, s ^ n ∈ spanIn R {m}) : spanIn R S ⊆ radicalIn R {m} := by
  classical
  let J : Ideal R := Ideal.span {⟨m, hm⟩}
  have key : ∀ x : R, (x : K'') ∈ spanIn R {m} ↔ x ∈ J := by
    intro x
    simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton, J]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext (by rw [← ha]; rfl)⟩
    · rintro ⟨a, ha⟩; exact ⟨a, by rw [← ha]; rfl⟩
  intro f hf
  have hf' : f ∈ Submodule.span R S := hf
  clear hf
  have : ∃ hfR : f ∈ R, (⟨f, hfR⟩ : R) ∈ J.radical := by
    induction hf' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨hxR, n, hn⟩ := hS x hx
      exact ⟨hxR, n, (key _).1 (by simpa using hn)⟩
    | zero => exact ⟨R.zero_mem, J.radical.zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      exact ⟨R.add_mem hx1 hy1, J.radical.add_mem hx2 hy2⟩
    | smul a x _ hx =>
      obtain ⟨hx1, hx2⟩ := hx
      exact ⟨R.mul_mem a.2 hx1, J.radical.mul_mem_left a hx2⟩
  obtain ⟨hfR, n, hn⟩ := this
  refine ⟨hfR, n, ?_⟩
  have := (key (⟨f, hfR⟩ ^ n)).2 hn
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BaseRestriction.subset_rad_algebraMap_of_subset_span {R : Subalgebra k K''} {πu : Set K''} {πd : Set K'} {m : K'}
    (hπ : πu ⊆ spanIn R (algebraMap K' K'' '' πd)) (hm : m ∈ comapBase (K := K') R)
    (hd : πd ⊆ radicalIn (comapBase (K := K') R) {m}) : πu ⊆ radicalIn R {algebraMap K' K'' m} := by
  refine hπ.trans (spanIn_subset_rad hm ?_)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨hgR, n, hn⟩ := hd hg
  refine ⟨hgR, n, ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
  refine Submodule.mem_span_singleton.2 ⟨⟨algebraMap K' K'' c, c.2⟩, ?_⟩
  have hc' : (c : K') * m = g ^ n := hc
  show algebraMap K' K'' (c : K') * algebraMap K' K'' m = algebraMap K' K'' g ^ n
  rw [← map_mul, hc', map_pow]
end
end BaseRestriction

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BaseRestriction.equivariant_torusQuotient_of_lifts [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mt : ℕ} {s : Fin e → k}
    {t : Fin mt → k} {φ : k →+* k} {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ}
    {X' : FrameOverBase F₀ l K'} {X'' : FrameOverBase F₀ (l + 1) K''} {Nn Dd : IdealSheaf k K'} {r : ℕ} {T : K''} {Wp Vp : PointSpace k K''}
    (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp)
    (hL : ∀ P ∈ untiltTube (V := V) (t := t) X'.F (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r))), ∀ Q, IsMove (some N) X' P Q true →
      ∃ (P'' Q'' : UntiltPoint V k K'' t) (vb : O), UntiltPointLiesOver P'' P ∧ UntiltPointLiesOver Q'' Q ∧
        P'' ∈ untiltTube X''.F (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)) ∧ Q'' ∈ untiltTube X''.F X''.F.X ∧
        IsTiltAt P'' T vb ∧ IsTiltAt Q'' T vb ∧ untiltIdealNorm X''.F.X X''.F.π P'' = untiltIdealNorm X'.F.X X'.F.π P)
    (hπ : ∀ R ∈ normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r),
      pullback X''.F.X X''.F.π R ⊆ spanIn R (algebraMap K' K'' '' pullback X'.F.X X'.F.π (comapBase (K := K') R)))
    (hEq : IsEquivariant V t (some N) X'' (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)))
    (hGood : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)), IsLogRegular (pullback X'.F.X X'.F.π) R) :
    IsEquivariant V t (some N) X' (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r))) := by
  refine ⟨hGood, fun P hP Q hQ => ?_⟩
  obtain ⟨P'', Q'', vb, hOP, hOQ, hP'', hQ'', htP, htQ, hrad⟩ := hL P hP Q hQ
  obtain ⟨-, -, hCy, -, -, -, -, -, hv, -, -, hWp, hVp, -, -, -, -, -⟩ := H
  have hP''X : P'' ∈ untiltTube X''.F X''.F.X := by
    refine ⟨hP''.1, hP''.2.1, ?_, hP''.2.2.2⟩
    obtain ⟨R0, hR0, hc⟩ := hP''.2.2.1
    obtain ⟨R1, hR1, -, -, -, -, -, -, hd1⟩ := hR0
    obtain ⟨J, -, hWeq⟩ := hWp
    have hR1' : R1 ∈ normalizedBlowup X''.F.X J := hWeq ▸ hVp.1 hR1
    obtain ⟨R2, hR2, -, -, -, -, -, -, hd2⟩ := hR1'
    exact ⟨R2, hR2, WeightIdealValueSet.isCenter_of_dominates (WeightIdealValueSet.isCenter_of_dominates hc hd1) hd2⟩
  have hmove : IsMove (some N) X'' P'' Q'' true := by
    refine ⟨hP''X, hQ'', ?_, ?_⟩
    · obtain ⟨c, j, j', τ, τ', hl, hl', hsc, hd⟩ := hQ.2.2.1
      refine ⟨c, j, j', τ, τ', BaseRestriction.isLiftOf_of_over hCy hOP hl, BaseRestriction.isLiftOf_of_over hCy hOQ hl', hsc, ?_⟩
      rw [hrad]; exact hd
    · intro i
      rw [hv]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
        exact ⟨vb, 1, htP, by rw [mul_one]; exact htQ, by simp⟩
      · rw [Fin.snoc_castSucc]
        obtain ⟨b, c, h1, h2, h3⟩ := hQ.2.2.2 i
        exact ⟨b, c, BaseRestriction.isTiltAt_algebraMap_of_over hCy hOP h1, BaseRestriction.isTiltAt_algebraMap_of_over hCy hOQ h2, h3⟩
  obtain ⟨R'', hR'', hs, hm⟩ := hEq.2 P'' hP'' Q'' hmove
  refine ⟨comapBase (K := K') R'', ⟨R'', hR'', rfl⟩, BaseRestriction.sameGeomCenter_comapBase hCy hOP hOQ hs, fun m hm' => ?_⟩
  have hup : algebraMap K' K'' m ∈ boundaryMonoid (pullback X''.F.X X''.F.π) R'' :=
    ⟨hm'.1, by simpa using hm'.2.1, BaseRestriction.subset_rad_algebraMap_of_subset_span (hπ R'' hR'') hm'.1 hm'.2.2⟩
  rw [← BaseRestriction.v_algebraMap_eq_of_over hOQ m, ← BaseRestriction.v_algebraMap_eq_of_over hOP m]
  exact hm _ hup
end

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.cubeEquivariantTorusQuotient_of_liftMove (hL : ExistsLiftOfOpenMoveOfCube k) (hPi : BoundaryIdealGeneratedByBase k) : EquivariantTorusQuotientOfCube k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp c₀ H hc hC hEq hGood
  exact BaseRestriction.equivariant_torusQuotient_of_lifts H (hL K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp c₀ H hc hC)
    (hPi K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H) hEq hGood

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
