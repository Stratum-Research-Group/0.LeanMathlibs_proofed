import Foliation.AllRanks.Global.Stages.UnitRootTransforms
import Foliation.AllRanks.Global.Stages.ChartRingHomExt
import Foliation.AllRanks.Global.Stages.ChartRestrictionStatement
import Foliation.AllRanks.Global.Stages.RootAdjoinedRingAwayDerivations
import Foliation.AllRanks.Global.Stages.InvariantOrderAndLocalization
import Foliation.AllRanks.Global.Stages.RestrictionExists
import Foliation.AllRanks.Global.Stages.UnitOfChart
import Foliation.AllRanks.Global.Stages.BasisRestriction
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Polynomial

universe u

set_option backward.isDefEq.respectTransparency false

theorem sum_single_mul {R : Type*} [CommRing R] {r : ℕ} (i : Fin r) (c : R) (X : Fin r → R) :
    ∑ j, c * (Pi.single i (1 : R) : Fin r → R) j * X j = c * X i := by
  simp [Pi.single_apply]

theorem sum_mul_single {R : Type*} [CommRing R] {r : ℕ} (j : Fin r) (c : R) (η : Fin r → R) :
    ∑ i, η i * (c * (Pi.single i (1 : R) : Fin r → R) j) = η j * c := by
  simp [Pi.single_apply, eq_comm]

private theorem sum_comp_finCast {R : Type*} [AddCommMonoid R] {a b : ℕ} (h : b = a) (F : Fin b → R) :
    ∑ x : Fin a, F (Fin.cast h.symm x) = ∑ y, F y := by
  subst h
  rfl

theorem derivation_eq_of_eq_on_base {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] (S : Submonoid A)
    [IsLocalization S B] (I : Ideal B) (sg : B ⧸ I →+* C) (DW : IntDerivation (B ⧸ I)) {k : ℕ} (DM : Fin k → IntDerivation C)
    (P : Fin k → C)
    (hA : ∀ a : A, sg (DW (Ideal.Quotient.mk I (algebraMap A B a))) =
      ∑ l, P l * DM l (sg (Ideal.Quotient.mk I (algebraMap A B a)))) :
    ∀ f, sg (DW f) = ∑ l, P l * DM l (sg f) := by
  intro f
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective f
  have key := Foliation.AllRanks.Global.Stages.RootAdjoinedRingAway.leibniz_eq_zero_of_isLocalization S (sg.comp (Ideal.Quotient.mk I))
    (fun y => sg (DW (Ideal.Quotient.mk I y)) - ∑ l, P l * DM l (sg (Ideal.Quotient.mk I y))) ?_ ?_ b
  · exact sub_eq_zero.mp key
  · intro x y
    have hs : ∀ u v : C, ∀ Q R : Fin k → C,
        ∑ l, P l * (u * Q l + v * R l) = u * ∑ l, P l * Q l + v * ∑ l, P l * R l := by
      intro u v Q R
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [RingHom.comp_apply, _root_.map_mul, Derivation.leibniz, smul_eq_mul, _root_.map_add]
    rw [hs]
    ring
  · intro a
    exact sub_eq_zero.mpr (hA a)

theorem isBaseChangeMove_of_invertible_matrix {T1 : Type u} [CommRing T1] {W Z : PointedDatum.{u, u} T1} (σ : W.M →+* Z.M) (h : Z.Δ.rank = W.Δ.rank)
    (Pm : Matrix (Fin W.Δ.rank) (Fin W.Δ.rank) Z.M) (hPm : IsUnit Pm.det)
    (hclaim : ∀ j f, σ (W.Δ.derivation j f) = ∑ l, Pm j l * Z.Δ.derivation (Fin.cast h.symm l) (σ f))
    (hR : Z.Δ.ideal = W.Δ.ideal.map σ) (hπ : Z.π.comp σ = W.π) (hn : Z.n = W.n) : IsBaseChangeMove W Z := by
  refine ⟨σ, h, Pm⁻¹, Matrix.isUnit_nonsing_inv_det Pm hPm, ?_, hR, hπ, hn⟩
  intro i f
  have hv : (fun j => σ (W.Δ.derivation j f)) = Pm.mulVec (fun l => Z.Δ.derivation (Fin.cast h.symm l) (σ f)) := by
    funext j
    rw [hclaim j f]
    rfl
  have := congrFun (congrArg (fun v => Pm⁻¹.mulVec v) hv) i
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Pm hPm, Matrix.one_mulVec] at this
  rw [← this]
  rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem zigzag_chartDatum_of_restriction {T1 : Type u} [CommRing T1] [IsDomain T1] [IsLocalRing T1]
    {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (Δ' : DerivationDatum M') (hD' : Δ'.IsLieDatum)
    {r r' : ℕ} (hr : Δ.rank = r) (hr' : Δ'.rank = r') (cl : BlowupChartData M r) (c' : BlowupChartData M' r') (v' : List ℚ)
    (hcl : cl.ChartHypotheses Δ hr (1 :: v')) (hc' : c'.ChartHypotheses Δ' hr' v') (h0 : 0 < cl.numContacts) (hx0 : cl.contact ⟨0, h0⟩ ∈ Δ.ideal)
    (ha0 : cl.invariant ⟨0, h0⟩ = 1) (p2 : M →+* M') (ρ2 : (Fin Δ.rank → M) → (Fin Δ'.rank → M'))
    (hres : IsRestrictionDatum Δ (cl.contact ⟨0, h0⟩) (fun j => cl.transversalField ⟨0, h0⟩ (Fin.cast hr j)) Δ' p2 ρ2)
    (hw : c'.denominator = cl.denominator) (hN : c'.exponent = cl.exponent) (hF : c'.radicand = p2 cl.radicand) (hJ : ∀ e, c'.reesIdeal e = (cl.reesIdeal e).map p2)
    (Dt : Fin r → IntDerivation cl.AdjoinRadicalAway) (hext : cl.IsActionExtension Δ hr Dt) (D1c : DerivationDatum cl.chartRing) (hch : cl.IsChartDatum Δ hr Dt D1c)
    (DtM : Fin r' → IntDerivation c'.AdjoinRadicalAway) (hextM : c'.IsActionExtension Δ' hr' DtM) (D1M : DerivationDatum c'.chartRing)
    (hchM : c'.IsChartDatum Δ' hr' DtM D1M)
    (πl : cl.chartRing →+* T1) (π'' : c'.chartRing →+* T1)
    (hπM : ∀ f, π'' (algebraMap M' c'.chartRing (p2 f)) = πl (algebraMap M cl.chartRing f)) (hπs : π'' c'.radicalInChart = πl cl.radicalInChart)
    (hs0 : πl cl.radicalInChart ≠ 0) (n n' : ℕ) (hnn : n' + 1 = n)
    (hOk : (⟨cl.chartRing, D1c, n, πl⟩ : PointedDatum.{u, u} T1).IsDatumWithIdealInKer) (hOk' : (⟨c'.chartRing, D1M, n', π''⟩ : PointedDatum.{u, u} T1).IsDatumWithIdealInKer) :
    MoveZigzag (⟨cl.chartRing, D1c, n, πl⟩ : PointedDatum.{u, u} T1) ⟨c'.chartRing, D1M, n', π''⟩ := by

  have hw1 : 1 ≤ cl.denominator := hcl.2.1
  have hx : cl.chartContact ⟨0, h0⟩ ∈ cl.chartRing := by
    have := BlowupChartTransforms.ι_mul_radicalZpow_neg_mem_of_mem_Jr_of_eq_mul cl hw1 (n := (cl.scaledWeight ⟨0, h0⟩ : ℤ)) (e := 1 / cl.invariant ⟨0, h0⟩) ?_
      (hcl.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, h0⟩)
    · exact this
    · push_cast
      rw [hcl.2.2.2.2.2.2.2.2.1 ⟨0, h0⟩, mul_one_div]
  obtain ⟨hch_r, -, -, hchR⟩ := id hch
  have hp : 0 < D1c.rank := by omega
  obtain ⟨m, hm⟩ := exists_unit_derivation_first_contact Δ hr cl (1 :: v') hcl h0 ha0 Dt hext D1c hch hch_r hx
  have hxtR : (⟨cl.chartContact ⟨0, h0⟩, hx⟩ : cl.chartRing) ∈ D1c.ideal :=
    hchR ▸ xt_mem_R1 Δ hr cl (1 :: v') hcl h0 ha0 hx hx0
  set xt : cl.chartRing := ⟨cl.chartContact ⟨0, h0⟩, hx⟩ with hxt_def
  set i0 : Fin D1c.rank := Fin.cast hch_r.symm ⟨0, by omega⟩ with hi0_def
  set e : cl.chartRing := D1c.derivation i0 xt with he_def
  have hπxt : πl xt = 0 := RingHom.mem_ker.mp (hOk.2 hxtR)
  have hπe : πl e = 1 := by rw [hm]; simp [hπxt]

  obtain ⟨τL, hτι, hτsL, -, hτonto, hτker, hrest⟩ :=
    (AnyUniverse.blowupChartRestriction Δ hr cl (1 :: v') h0 hcl hx0 ha0).2 Δ' p2 ρ2 hr' c' hD' hres hc' hw hN hF hJ
  obtain ⟨τ, hτ, hRM, ρ1, hρon, hρsemi, hρact, hρker, -⟩ :=
    hrest Dt hext D1c hch DtM hextM D1M hchM hx
  have hτxt : τ xt = 0 := by
    apply Subtype.ext
    rw [hτ, ZeroMemClass.coe_zero]
    exact (hτker _ hx).mpr ⟨0, 1, one_mem _, by simp⟩
  have hτe : τ e = 1 := by rw [hm]; simp [hτxt]
  have hτs : τ cl.radicalInChart = c'.radicalInChart := Subtype.ext (by rw [hτ]; exact hτsL)
  have hτalg : ∀ f, τ (algebraMap M cl.chartRing f) = algebraMap M' c'.chartRing (p2 f) :=
    fun f => Subtype.ext (by rw [hτ]; exact hτι f)
  have hπτ : π''.comp τ = πl :=
    chartRing_ringHom_ext_of_domain cl (π''.comp τ) πl (fun f => by rw [RingHom.comp_apply, hτalg, hπM])
      (by rw [RingHom.comp_apply, hτs, hπs]) (by rw [RingHom.comp_apply, hτs, hπs]; exact hs0)
  have hτsurj : Function.Surjective τ := by
    intro m'
    obtain ⟨m0, hm0, hmm⟩ := hτonto m'.1 m'.2
    exact ⟨⟨m0, hm0⟩, Subtype.ext (by rw [hτ]; exact hmm)⟩

  obtain ⟨Dh, hcomp, hΔe⟩ := exists_datum_localization D1c hOk.1 e
  have hπe_unit : IsUnit (πl e) := by rw [hπe]; exact isUnit_one
  let πe : Localization.Away e →+* T1 := IsLocalization.Away.lift e hπe_unit
  have hπe_alg : ∀ a, πe (algebraMap cl.chartRing (Localization.Away e) a) = πl a :=
    IsLocalization.Away.lift_eq e hπe_unit
  let Pe : PointedDatum.{u, u} T1 :=
    ⟨Localization.Away e, D1c.baseChange (algebraMap cl.chartRing (Localization.Away e)) Dh, n, πe⟩
  have hPeOk : Pe.IsDatumWithIdealInKer := by
    refine ⟨hΔe, Ideal.map_le_iff_le_comap.mpr fun a ha => ?_⟩
    rw [Ideal.mem_comap, RingHom.mem_ker, hπe_alg]
    exact RingHom.mem_ker.mp (hOk.2 ha)
  have move1 : IsBaseChangeMove (⟨cl.chartRing, D1c, n, πl⟩ : PointedDatum.{u, u} T1) Pe := by
    refine ⟨algebraMap cl.chartRing (Localization.Away e), rfl, 1, by simp, fun i f => ?_, rfl,
      RingHom.ext hπe_alg, rfl⟩
    rw [sum_one_matrix_mul]
    exact hcomp i f

  obtain ⟨r0, hr0⟩ : ∃ r0, D1c.rank = r0 + 1 := ⟨D1c.rank - 1, by omega⟩
  have hΔeD : ∀ i b, Dh i (algebraMap cl.chartRing (Localization.Away e) b) =
      algebraMap cl.chartRing (Localization.Away e) (D1c.derivation i b) := hcomp
  let Δe : DerivationDatum (Localization.Away e) := D1c.baseChange (algebraMap cl.chartRing (Localization.Away e)) Dh
  have hu : IsLocalization.Away.invSelf e *
      Δe.derivation i0 (algebraMap cl.chartRing (Localization.Away e) xt) = 1 := by
    show _ * Dh i0 _ = 1
    rw [hΔeD, mul_comm]
    exact IsLocalization.Away.mul_invSelf e
  have hxe : algebraMap cl.chartRing (Localization.Away e) xt ∈ Δe.ideal := Ideal.mem_map_of_mem _ hxtR
  obtain ⟨ΔW, hrW, ρW, hΔWdat, hRes, hform⟩ :=
    exists_restriction_datum Δe hΔe (algebraMap cl.chartRing (Localization.Away e) xt) hxe r0 hr0 i0
      (IsLocalization.Away.invSelf e) hu
  subst hrW
  simp only [Fin.cast_eq_self] at hform
  have hform2 : ∀ (j : Fin ΔW.rank) (f : Localization.Away e),
      ΔW.derivation j (Ideal.Quotient.mk (Ideal.span {algebraMap cl.chartRing (Localization.Away e) xt}) f) =
        Ideal.Quotient.mk _ (Dh (Fin.cast hr0.symm ((Fin.cast hr0 i0).succAbove j)) f -
          Dh (Fin.cast hr0.symm ((Fin.cast hr0 i0).succAbove j)) (algebraMap cl.chartRing (Localization.Away e) xt) *
            IsLocalization.Away.invSelf e * Dh i0 f) := hform
  have hxeK : ∀ a ∈ Ideal.span {algebraMap cl.chartRing (Localization.Away e) xt}, πe a = 0 := by
    intro a ha
    have hle : Ideal.span {algebraMap cl.chartRing (Localization.Away e) xt} ≤ RingHom.ker πe := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hπe_alg, hπxt]
    exact RingHom.mem_ker.mp (hle ha)
  let πW : (Localization.Away e ⧸ Ideal.span {algebraMap cl.chartRing (Localization.Away e) xt}) →+* T1 :=
    Ideal.Quotient.lift _ πe hxeK
  let Wn : PointedDatum.{u, u} T1 :=
    ⟨Localization.Away e ⧸ Ideal.span {algebraMap cl.chartRing (Localization.Away e) xt}, ΔW, n', πW⟩
  have hWR : ΔW.ideal = Δe.ideal.map (Ideal.Quotient.mk _) := hRes.2.2.2.2.2.2.2.2.2
  have hWOk : Wn.IsDatumWithIdealInKer := by
    refine ⟨hΔWdat, ?_⟩
    show ΔW.ideal ≤ RingHom.ker πW
    rw [hWR]
    refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, Ideal.Quotient.lift_mk]
    exact RingHom.mem_ker.mp (hPeOk.2 ha)
  have move2 : IsRestrictionMove Pe Wn :=
    ⟨_, _, _, ρW, hRes, RingHom.ext fun a => by
      show πW (Ideal.Quotient.mk _ a) = πe a
      exact Ideal.Quotient.lift_mk _ _ _, hnn⟩

  have hτe_unit : IsUnit (τ e) := by rw [hτe]; exact isUnit_one
  let τe : Localization.Away e →+* c'.chartRing := IsLocalization.Away.lift e hτe_unit
  have hτe_alg : ∀ a, τe (algebraMap cl.chartRing (Localization.Away e) a) = τ a :=
    IsLocalization.Away.lift_eq e hτe_unit
  have hτeK : ∀ a ∈ Ideal.span {algebraMap cl.chartRing (Localization.Away e) xt}, τe a = 0 := by
    intro a ha
    have hle : Ideal.span {algebraMap cl.chartRing (Localization.Away e) xt} ≤ RingHom.ker τe := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hτe_alg, hτxt]
    exact RingHom.mem_ker.mp (hle ha)
  let σ : (Localization.Away e ⧸ Ideal.span {algebraMap cl.chartRing (Localization.Away e) xt}) →+* c'.chartRing :=
    Ideal.Quotient.lift _ τe hτeK
  have hσ : ∀ a, σ (Ideal.Quotient.mk _ (algebraMap cl.chartRing (Localization.Away e) a)) = τ a := by
    intro a
    rw [Ideal.Quotient.lift_mk, hτe_alg]
  have hσu : σ (Ideal.Quotient.mk _ (IsLocalization.Away.invSelf e)) = 1 := by
    have h1 : σ (Ideal.Quotient.mk _ (algebraMap cl.chartRing (Localization.Away e) e)) *
        σ (Ideal.Quotient.mk _ (IsLocalization.Away.invSelf e)) = 1 := by
      rw [← _root_.map_mul, ← _root_.map_mul, IsLocalization.Away.mul_invSelf, _root_.map_one, _root_.map_one]
    rwa [hσ, hτe, one_mul] at h1

  haveI : Nontrivial c'.chartRing := π''.domain_nontrivial
  have hact0 : ∀ η ∈ D1c.fieldsVanishingOn [xt], ∑ i, η i * D1c.derivation i xt = 0 :=
    fun η hη => hη xt (List.mem_singleton_self _)
  have hsub : ∀ (i : Fin D1c.rank) (c : cl.chartRing) (X : Fin D1c.rank → cl.chartRing),
      ∑ l, (e • Pi.single i (1 : cl.chartRing) - c • Pi.single i0 (1 : cl.chartRing) : Fin D1c.rank → cl.chartRing) l * X l =
        e * X i - c * X i0 := by
    intro i c X
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, sum_single_mul]
  have hG : ∀ i, e • Pi.single i (1 : cl.chartRing) - D1c.derivation i xt • Pi.single i0 (1 : cl.chartRing) ∈ D1c.fieldsVanishingOn [xt] := by
    intro i y hy
    rw [List.mem_singleton] at hy
    subst hy
    show ∑ l, _ * D1c.derivation l xt = 0
    rw [hsub, ← he_def]
    ring
  have h0G : (0 : Fin D1c.rank → cl.chartRing) ∈ D1c.fieldsVanishingOn [xt] := by
    intro y _
    show ∑ l, (0 : Fin D1c.rank → cl.chartRing) l * D1c.derivation l y = 0
    simp
  have hclos : ∀ η ∈ D1c.fieldsVanishingOn [xt], ∀ ζ ∈ D1c.fieldsVanishingOn [xt], ∀ f : cl.chartRing, f • η + ζ ∈ D1c.fieldsVanishingOn [xt] := by
    intro η hη ζ hζ f y hy
    have h1 : ∑ i, η i * D1c.derivation i y = 0 := hη y hy
    have h2 : ∑ i, ζ i * D1c.derivation i y = 0 := hζ y hy
    show ∑ i, (f • η + ζ) i * D1c.derivation i y = 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum, h1, h2, mul_zero, add_zero]
  have hdec : ∀ η ∈ D1c.fieldsVanishingOn [xt], e • η =
      ∑ i, η i • (e • Pi.single i (1 : cl.chartRing) - D1c.derivation i xt • Pi.single i0 (1 : cl.chartRing)) := by
    intro η hη
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, sum_mul_single]
    have h3 : ∑ i, η i * (D1c.derivation i xt * (Pi.single i0 (1 : cl.chartRing) : Fin D1c.rank → cl.chartRing) k) =
        (∑ i, η i * D1c.derivation i xt) * (Pi.single i0 (1 : cl.chartRing) : Fin D1c.rank → cl.chartRing) k := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3, hact0 η hη]
    ring
  have hs' : ∀ c : c'.chartRing, τ cl.radicalInChart * c = 0 → c = 0 := by
    intro c hc
    rw [hτs] at hc
    apply Subtype.ext
    have h4 := congrArg Subtype.val hc
    simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero] at h4
    exact (BlowupChartTransforms.isUnit_radical c').mul_right_eq_zero.mp h4
  obtain ⟨hrr, hdet⟩ := exists_basis_restriction τ hτsurj hr0 (D1c.fieldsVanishingOn [xt]) h0G hclos ρ1 hρon hρsemi xt e cl.radicalInChart
    (fun η hη h => by
      obtain ⟨n, ζ, hζ, hEq⟩ := (hρker η hη).mp h
      exact ⟨n, ζ, hζ, funext fun i => hEq i⟩) hτxt hτe hs' (fun i => D1c.derivation i xt) i0 rfl hG hdec

  have hsum : ∀ (η : Fin D1c.rank → cl.chartRing) (b : c'.chartRing),
      ∑ x : Fin ΔW.rank, ρ1 η (Fin.cast hrr.symm x) * D1M.derivation (Fin.cast hrr.symm x) b = D1M.action (ρ1 η) b :=
    fun η b => sum_comp_finCast hrr (fun l => ρ1 η l * D1M.derivation l b)
  have move3 : IsBaseChangeMove Wn (⟨c'.chartRing, D1M, n', π''⟩ : PointedDatum.{u, u} T1) := by
    refine isBaseChangeMove_of_invertible_matrix (W := Wn) (Z := ⟨c'.chartRing, D1M, n', π''⟩) σ hrr _ hdet ?_ ?_ ?_ rfl
    · intro j
      refine derivation_eq_of_eq_on_base (A := cl.chartRing) (Submonoid.powers e) _ σ (ΔW.derivation j)
        (fun l => D1M.derivation (Fin.cast hrr.symm l)) _ ?_
      intro a
      rw [hform2 j]
      simp only [Matrix.of_apply, _root_.map_sub, _root_.map_mul, hΔeD, hσ, hσu, mul_one]
      rw [hsum]
      rw [hρact _ (hG _) a]
      show _ = τ (∑ i, _ * D1c.derivation i a)
      rw [hsub, _root_.map_sub, _root_.map_mul, _root_.map_mul, hτe, one_mul]
    · show D1M.ideal = ΔW.ideal.map σ
      rw [hRM, hWR]
      show _ = ((D1c.ideal.map (algebraMap cl.chartRing (Localization.Away e))).map _).map σ
      rw [Ideal.map_map, Ideal.map_map]
      congr 1
      exact RingHom.ext fun a => (hσ a).symm
    · show π''.comp σ = πW
      refine Ideal.Quotient.ringHom_ext (IsLocalization.ringHom_ext (Submonoid.powers e)
        (RingHom.ext fun a => ?_))
      simp only [RingHom.comp_apply, hσ]
      show π'' (τ a) = πW (Ideal.Quotient.mk _ _)
      rw [Ideal.Quotient.lift_mk, hπe_alg]
      exact RingHom.congr_fun hπτ a
  exact MoveZigzag.head hOk (Or.inl move1) (MoveZigzag.head hPeOk (Or.inr (Or.inr (Or.inl move2)))
    (MoveZigzag.head hWOk (Or.inl move3) (MoveZigzag.refl _ hOk')))

theorem chartRestrictionTransformsJoin : ChartRestrictionTransformsJoin.{u} := by
  intro T1 _ _ _ M M' _ _ Δ Δ' hD' r r' hr hr' cl c' v' hcl hc' h0 hx0 ha0 p2 ρ2 hres hw hN hF hJ Dt hext
    D1c hch DtM hextM D1M hchM πl π'' hπM hπs hs0 n n' hnn hOk hOk'
  exact zigzag_chartDatum_of_restriction Δ Δ' hD' hr hr' cl c' v' hcl hc' h0 hx0 ha0 p2 ρ2 hres hw hN hF hJ Dt hext D1c hch
    DtM hextM D1M hchM πl π'' hπM hπs hs0 n n' hnn hOk hOk'

end Foliation.AllRanks.Global.Stages

end
