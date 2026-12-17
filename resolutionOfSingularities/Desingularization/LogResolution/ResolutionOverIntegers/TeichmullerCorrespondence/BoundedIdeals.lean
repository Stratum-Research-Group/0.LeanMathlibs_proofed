import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.IdealNormPowers
open Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

def boundedIdeal {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) (O : PointSpace k K) (G : LocalSeminorm k K → ℝ) (D : ℕ) : IdealSheaf k K :=
  fun R => {h | h ∈ R ∧ ∀ w ∈ boundaryTube F O, w.IsCentredAt R → w.v h ≤ G w ^ D}

theorem pow_subset (S : Subalgebra k K) (T : Set K) (hT : T ⊆ S) : ∀ e : ℕ, T ^ e ⊆ S := by
  intro e
  induction e with
  | zero => intro g hg; rw [pow_zero, Set.mem_one] at hg; subst hg; exact S.one_mem
  | succ e ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hg
    exact S.mul_mem (ih ha) (hT hb)

theorem one_mem_boundaryIdeal_top (hVar : VarietyProperties k) {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) : (1 : K) ∈ F.π ⊤ := by
  have htop : (⊤ : Subalgebra k K) ∈ F.X := hVar.top F.var
  obtain ⟨A, hA, htA, hAX⟩ := hVar.pt F.var htop
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := F.idl A hA hAX
  rw [hS ⊤ htA]
  have hf : f ∈ spanIn (⊤ : Subalgebra k K) S := Submodule.subset_span hfS
  have : (1 : K) = (⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) • f := by
    rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hf0).symm
  rw [this]; exact Submodule.smul_mem _ _ hf

theorem boundedIdeal_eq_of_one_mem_boundaryIdeal (hP : ValuativePointProperties k) (hId : IdealSheafProperties k) {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) (O : PointSpace k K) (G : LocalSeminorm k K → ℝ) (D : ℕ)
    (hOX : O ⊆ F.X) {R : Subalgebra k K} (hRX : R ∈ F.X) (h1 : (1 : K) ∈ F.π R) :
    boundedIdeal F O G D R = (R : Set K) := by
  ext h
  refine ⟨fun hh => hh.1, fun hh => ⟨hh, ?_⟩⟩
  rintro w ⟨-, -, R0, ⟨hR0O, hR0z⟩, hc0⟩ hc
  exfalso
  have hEq : R = R0 := hP.cen_uniq F.var hRX (hOX hR0O) hc hc0
  subst hEq
  rw [hId.pull_self F.var F.idl hRX] at hR0z
  exact hR0z h1

theorem boundedIdeal_eq_idealIntegralClosure_pow (hB : ChartAxioms k) (hVar : VarietyProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) (hV : ValuativeCriterion k) (hP : ValuativePointProperties k)
    {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) (O : PointSpace k K) (G : LocalSeminorm k K → ℝ) (hOX : O ⊆ F.X)
    (hG : ∀ w ∈ boundaryTube F O, 0 < G w) {A : Subalgebra k K} (hA : IsNormalAffineChart A) (hAO : spec A ⊆ O)
    {d : ℕ} {T : Finset K} (hTA : ∀ f ∈ T, f ∈ A)
    (hcos : IsCosupportedIn (spec A) (fun R' => spanIn R' (T : Set K)) (pullback F.X F.π))
    (hval : ∀ w ∈ boundaryTube F (spec A), G w ^ d = ⨆ f ∈ T, w.v f) {e : ℕ} :
    ∀ R' ∈ spec A, boundedIdeal F O G (d * e) R' = idealIntegralClosure R' ((T : Set K) ^ e) := by
  intro R' hR'
  have hR'X : R' ∈ F.X := hOX (hAO hR')
  have hloc := (hB.spec_iff (A := A) (R := R')).1 hR'
  have hAR : A ≤ R' := hloc.2.1
  have hpt : IsChartPoint R' := ⟨A, hA, hR'⟩
  have hnorm : IsNormal R' := (hB.pt hpt).2.1
  have hTR : (T : Set K) ⊆ R' := fun f hf => hAR (hTA f hf)
  have hT'R : (T : Set K) ^ e ⊆ R' := pow_subset R' _ hTR e
  have hiclR : idealIntegralClosure R' ((T : Set K) ^ e) ⊆ R' := fun x hx => (hI.sub hnorm hT'R hx).1
  by_cases hz : (1 : K) ∈ pullback F.X F.π R'
  · rw [hId.pull_self F.var F.idl hR'X] at hz
    rw [boundedIdeal_eq_of_one_mem_boundaryIdeal hP hId F O G _ hOX hR'X hz]
    apply le_antisymm (α := Set K) _ hiclR
    intro x hx
    apply (hI.span (R := R') (I := (T : Set K) ^ e)).2.2.1
    have h1 : (1 : K) ∈ spanIn R' ((T : Set K) ^ e) := by
      have hz' := hcos R' hR' (by rw [hId.pull_self F.var F.idl hR'X]; exact hz)
      obtain ⟨-, n, hn⟩ := hz'
      rw [one_pow, spanIn_spanIn] at hn
      have := Submodule.pow_mem_pow _ hn e
      rw [one_pow, Submodule.span_pow] at this
      exact this
    have : x = (⟨x, hx⟩ : R') • (1 : K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [this]; exact Submodule.smul_mem _ _ h1
  · have htube : ∀ w : LocalSeminorm k K, w.IsCentredAt R' → w.R ∈ F.X → (1 : K) ∈ F.π w.R →
        w ∈ boundaryTube F O ∧ w ∈ boundaryTube F (spec A) :=
      fun w hc hX hπ => ⟨⟨hX, hπ, R', ⟨hAO hR', hz⟩, hc⟩, ⟨hX, hπ, R', ⟨hR', hz⟩, hc⟩⟩
    have hmax : ∀ w : LocalSeminorm k K, w ∈ boundaryTube F O → w ∈ boundaryTube F (spec A) →
        ∃ g ∈ T, G w ^ d = w.v g ∧ ∀ f ∈ T, w.v f ≤ w.v g := by
      intro w hw hwA
      have hpos : 0 < ⨆ f ∈ T, w.v f := by rw [← hval w hwA]; exact pow_pos (hG w hw) d
      obtain ⟨g, hg, h1, h2⟩ := exists_iSup_eq_of_pos T w.v w.nonneg hpos
      exact ⟨g, hg, by rw [hval w hwA, h1], h2⟩
    have hpowD : ∀ w : LocalSeminorm k K, G w ^ (d * e) = (G w ^ d) ^ e := fun w => pow_mul _ _ _
    ext h
    constructor
    · rintro ⟨hhR, hle⟩
      obtain ⟨w0, hw0top, hw0c⟩ := hV.ex hpt
      have hw0X : w0.R ∈ F.X := by rw [hw0top]; exact hVar.top F.var
      have hw0π : (1 : K) ∈ F.π w0.R := by rw [hw0top]; exact one_mem_boundaryIdeal_top hVar F
      obtain ⟨hw0, hw0A⟩ := htube w0 hw0c hw0X hw0π
      obtain ⟨g0, hg0, hg0v, -⟩ := hmax w0 hw0 hw0A
      have hg0R : g0 ∈ w0.R := hw0c.1 (hTR (by exact_mod_cast hg0))
      have hne : g0 ^ e ≠ 0 := by
        intro h0
        have : w0.v (g0 ^ e) = 0 := by rw [h0]; exact toFun_zero w0
        rw [toFun_pow w0 hg0R, ← hg0v] at this
        exact (pow_pos (pow_pos (hG w0 hw0) d) e).ne' this
      have hfin : ((T : Set K) ^ e).Finite := by
        classical
        rw [← Finset.coe_pow]; exact Finset.finite_toSet _
      refine (hV.test hpt hfin ⟨g0 ^ e, Set.pow_mem_pow (by exact_mod_cast hg0), hne⟩).2 ?_
      intro w hwtop hwc
      have hwX : w.R ∈ F.X := by rw [hwtop]; exact hVar.top F.var
      have hwπ : (1 : K) ∈ F.π w.R := by rw [hwtop]; exact one_mem_boundaryIdeal_top hVar F
      obtain ⟨hw, hwA⟩ := htube w hwc hwX hwπ
      obtain ⟨g, hg, hgv, -⟩ := hmax w hw hwA
      have hgR : g ∈ w.R := hwc.1 (hTR (by exact_mod_cast hg))
      refine ⟨g ^ e, Set.pow_mem_pow (by exact_mod_cast hg), ?_⟩
      have := hle w hw hwc
      rw [hpowD, hgv, ← toFun_pow w hgR] at this
      exact this
    · intro hh
      refine ⟨hiclR hh, ?_⟩
      intro w hw hwc
      have hwA : w ∈ boundaryTube F (spec A) := htube w hwc hw.1 hw.2.1 |>.2
      obtain ⟨g, hg, hgv, hgm⟩ := hmax w hw hwA
      have hgR : g ∈ w.R := hwc.1 (hTR (by exact_mod_cast hg))
      have hb := mem_point_and_toFun_le_pow_of_mem_pow w (T : Set K) (w.v g) (w.nonneg g)
        (fun f hf => ⟨hwc.1 (hTR hf), hgm f (by exact_mod_cast hf)⟩) e
      rw [hpowD, hgv]
      exact hI.norm hwc (fun x hx => (hb x hx).1) (hwc.1 (hiclR hh)) hh (pow_nonneg (w.nonneg g) e)
        (fun x hx => (hb x hx).2)

theorem exists_ne_zero_of_one_not_mem_pullback (hVar : VarietyProperties k) (hV : ValuativeCriterion k)
    {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) (O : PointSpace k K) (G : LocalSeminorm k K → ℝ)
    (hG : ∀ w ∈ boundaryTube F O, 0 < G w) {A : Subalgebra k K} (hA : IsNormalAffineChart A) (hAO : spec A ⊆ O)
    {d : ℕ} {T : Finset K}
    (hval : ∀ w ∈ boundaryTube F (spec A), G w ^ d = ⨆ f ∈ T, w.v f) {R' : Subalgebra k K} (hR' : R' ∈ spec A)
    (hz : (1 : K) ∉ pullback F.X F.π R') : ∃ g ∈ T, g ≠ 0 := by
  have hpt : IsChartPoint R' := ⟨A, hA, hR'⟩
  obtain ⟨w0, hw0top, hw0c⟩ := hV.ex hpt
  have hw0X : w0.R ∈ F.X := by rw [hw0top]; exact hVar.top F.var
  have hw0π : (1 : K) ∈ F.π w0.R := by rw [hw0top]; exact one_mem_boundaryIdeal_top hVar F
  have hw0 : w0 ∈ boundaryTube F O := ⟨hw0X, hw0π, R', ⟨hAO hR', hz⟩, hw0c⟩
  have hw0A : w0 ∈ boundaryTube F (spec A) := ⟨hw0X, hw0π, R', ⟨hR', hz⟩, hw0c⟩
  have hpos : 0 < ⨆ f ∈ T, w0.v f := by rw [← hval w0 hw0A]; exact pow_pos (hG w0 hw0) d
  obtain ⟨g, hg, h1, -⟩ := exists_iSup_eq_of_pos T w0.v w0.nonneg hpos
  refine ⟨g, hg, fun h0 => ?_⟩
  rw [h1, h0, toFun_zero] at hpos
  exact lt_irrefl _ hpos

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
