import Foliation.AllRanks.Local.TowerCharts.BlowupGlueNoFrame
import Foliation.AllRanks.Local.FrameFreeCharts.FramedBlowupDescent

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Curves.GlobalStep

section Glue

variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

open Classical in

theorem normalizedBlowup_glue_frame [CharZero k] (hG : FrameFreeCharts.NormalizedBlowupDescends.{u})
    (W : Model k K) (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β) (w : SeminormPoint k K)
    (A₀ : Subalgebra k K) (hA₀ : IsAffineChart A₀) (hAW : spec A₀ ⊆ W) (hcen : ∃ R ∈ spec A₀, w.HasCenter R)
    (ι : K →ₐ[k] E) (Kf : IntermediateField k E) (hKf : ∀ x : E, x ∈ Kf ↔ ∃ a : K, ι a = x)
    (hE : IsAlgClosed E) (hEalg : Algebra.IsAlgebraic Kf E)
    (wv : E → ℝ) (hwv : ∀ a ∈ A₀, wv (ι a) = w.v a)
    (Kt : IntermediateField Kf E) (St : Subalgebra k E) (Co : Finset E) {r : ℕ} (xp : Fin r → E) (α s : E → E)
    (hH : Curves.LocalToGlobal.GaloisChartHypotheses (A₀.map ι) wv (Fin.elim0 : Fin 0 → E) Kt St Co xp α s)
    (h5' : ∀ c ∈ Co, wv (s c) ≠ 0)
    (hB5 : ∀ g ∈ A₀, (∀ R ∈ spec A₀, g ∈ β R) → ∃ c ∈ St, ι g = (∏ i, xp i) * c) :
    ∃ (SA : Set K) (J : IdealSheaf k K), SA.Finite ∧ SA ⊆ A₀ ∧ IsCoherentIdeal W J ∧ IsCosupportedIn W J β ∧
      (∀ R ∈ spec A₀, J R = spanIn R SA) ∧
      St.comap ι ∈ normalizedBlowup W J ∧ w.HasCenter (St.comap ι) ∧
      (∃ (u : E) (e : Fin r → ℕ), u ∈ St ∧ u ≠ 0 ∧ u⁻¹ ∈ St ∧
        (∀ a ∈ SA, ∃ g ∈ St, ι a = g * (u * ∏ i, xp i ^ e i)) ∧
        u * ∏ i, xp i ^ e i ∈ (Submodule.span St (ι '' SA) : Set E)) ∧
      (∀ h ∈ St.comap ι, ∃ f ∈ A₀, ∃ g ∈ A₀, g ≠ 0 ∧ h = f / g ∧
        ∃ (u : E) (e : Fin r → ℕ), u ∈ St ∧ u ≠ 0 ∧ u⁻¹ ∈ St ∧ ι g = u * ∏ i, xp i ^ e i) ∧
      (∀ z ∈ St, ∃ a b : E, a ∈ Kt ∧ IsIntegral ((St.comap ι).map ι) a ∧ b ∈ Kt ∧
        IsIntegral ((St.comap ι).map ι) b ∧ b ≠ 0 ∧ b⁻¹ ∈ St ∧ z = a / b) := by
  obtain ⟨hfin, hgal, hloc, hStKt, hfrac, hCoSt, hxpCo, hic, hAtSt, hS2, hh3, hh4, -, vt, hvt1, hvt2, hvt3,
    hvt4, hvt5⟩ := hH
  obtain ⟨Sβ, hSβfin, hSβA, -, hSβ⟩ := hβ A₀ hA₀ hAW
  have := perfectBaseField_of_charZero' k
  have memKt : ∀ a : K, ι a ∈ Kt := fun a => Kt.algebraMap_mem ⟨ι a, (hKf _).2 ⟨a, rfl⟩⟩
  let Ktk : IntermediateField k E := Kt.restrictScalars k
  let φ : K →+* Ktk := (ι : K →+* E).codRestrict Ktk (fun a => memKt a)
  let _ : Algebra K Ktk := φ.toAlgebra
  have hφ : ∀ a : K, ((algebraMap K Ktk a : Ktk) : E) = ι a := fun a => rfl
  have _ : IsScalarTower k K Ktk := IsScalarTower.of_algebraMap_eq (fun c => Subtype.ext (by
    rw [hφ]; simp))
  let e : K ≃+* Kf := RingEquiv.ofBijective ((ι : K →+* E).codRestrict Kf (fun a => (hKf _).2 ⟨a, rfl⟩))
    ⟨fun a b h => ι.toRingHom.injective (congrArg Subtype.val h), fun x => by
      obtain ⟨a, ha⟩ := (hKf x).1 x.2; exact ⟨a, Subtype.ext ha⟩⟩
  have he : ∀ a, ((e a : Kf) : E) = ι a := fun a => rfl
  let j : Kt ≃+* Ktk := RingEquiv.mk (Equiv.mk (fun x => ⟨x.1, x.2⟩) (fun x => ⟨x.1, x.2⟩) (fun _ => rfl)
    (fun _ => rfl)) (fun _ _ => rfl) (fun _ _ => rfl)
  have hcomp : (algebraMap K Ktk).comp (e.symm : Kf →+* K) = (j : Kt →+* Ktk).comp (algebraMap Kf Kt) := by
    ext x
    show ι (e.symm x) = (x : E)
    rw [← he, RingEquiv.apply_symm_apply]
  have _ : FiniteDimensional Kf Kt := hfin
  have _ : IsGalois Kf Kt := hgal
  have _ : FiniteDimensional K Ktk := Module.Finite.of_equiv_equiv e.symm j hcomp
  have _ : IsGalois K Ktk := IsGalois.of_equiv_equiv hcomp
  let SL : Subalgebra k Ktk := St.comap Ktk.val
  have hSL : ∀ z : Ktk, z ∈ SL ↔ (z : E) ∈ St := fun z => Iff.rfl
  let At : Subalgebra k Ktk := ((integralClosure (A₀.map ι) E).restrictScalars k).comap Ktk.val
  have hAtm : ∀ z : Ktk, z ∈ At ↔ IsIntegral (A₀.map ι) (z : E) := fun z => Iff.rfl
  have hAt : (At : Set Ktk) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ A₀) ∧
      p.eval₂ (algebraMap K Ktk) x = 0} := by
    ext x
    exact ((Curves.LocalToGlobal.isIntegral_iff_of_embedding (algebraMap K Ktk) Ktk.val.toRingHom Subtype.val_injective ι (fun a => rfl)
      A₀ x)).symm
  have hStKt' : ∀ y ∈ St, y ∈ Ktk := fun y hy => hStKt hy
  let eSL : SL ≃+* St := RingEquiv.mk (Equiv.mk (fun z => ⟨(z.1 : E), z.2⟩)
    (fun y => ⟨⟨y.1, hStKt' _ y.2⟩, y.2⟩) (fun _ => rfl) (fun _ => rfl)) (fun _ _ => rfl) (fun _ _ => rfl)
  have _ : IsLocalRing St := hloc
  have _ : IsIntegrallyClosed St := hic
  have hlocL : IsLocalRing SL := eSL.symm.isLocalRing
  have hicL : IsIntegrallyClosed SL := IsIntegrallyClosed.of_equiv eSL.symm
  have hCoK : (Co : Set E) ⊆ Ktk := fun y hy => hStKt' _ (hCoSt y hy)
  let CoL : Finset Ktk := Co.subtype (· ∈ Ktk)
  have hCoL : ∀ z : Ktk, z ∈ CoL ↔ (z : E) ∈ Co := fun z => Finset.mem_subtype
  let xL : Fin r → Ktk := fun i => ⟨xp i, hCoK (hxpCo i)⟩
  let αL : Ktk → Ktk := fun z => if h : α z ∈ Kt then ⟨α z, h⟩ else 0
  let sL : Ktk → K := fun z => if h : ∃ a : K, a ∈ A₀ ∧ ι a = s z then h.choose else 0
  have hsL : ∀ c : Ktk, c ∈ CoL → sL c ∈ A₀ ∧ ι (sL c) = s c := by
    intro c hc
    have hcE := (hCoL c).1 hc
    obtain ⟨-, hsA, -⟩ := hh3 _ hcE
    have hex : ∃ a : K, a ∈ A₀ ∧ ι a = s c := by
      obtain ⟨a, ha, has⟩ := Subalgebra.mem_map.1 hsA; exact ⟨a, ha, has⟩
    simp only [sL, dif_pos hex]; exact hex.choose_spec
  have key := hG k K W hW w A₀ hA₀ hAW hcen Ktk At hAt SL hlocL ?frac CoL r xL αL sL ?hCoS ?hxCo hicL
    ?hAtS ?h2 ?h3 ?h4 Sβ hSβfin hSβA ?h5 ?h5' ?h6
  · obtain ⟨SA, J, hSAfin, hSAA, -, ⟨M, hpw⟩, hJidl, hJeq, hJcos, ha, -, hc1, hc2, -,
      ⟨uL, eL, huL, huL0, huLi, hspan⟩, hO1⟩ := key
    have hcosA : IsCosupportedIn (spec A₀) (fun R => spanIn R SA) (pullback W β) := by
      intro R hR
      rw [(ChartProperties.idealSheafAxioms k).pull_self hW hβ (hAW hR), hSβ R hR]
      intro z hz
      have hAR : A₀ ≤ R := Localizations.le_of_mem_spec hR
      refine ⟨mem_of_mem_spanIn_of_subset R (fun x hx => hAR (hSβA hx)) hz, M, ?_⟩
      have hz' : z ^ M ∈ Submodule.span R Sβ ^ M := Submodule.pow_mem_pow _ hz _
      rw [Submodule.span_pow] at hz'
      refine (Submodule.span_le.2 ?_) hz'
      intro y hy
      obtain ⟨f, rfl⟩ := Set.mem_pow.1 hy
      rw [List.prod_ofFn]
      exact Submodule.subset_span (Localizations.mem_span_of_le hAR (hpw (fun i => (f i : K)) fun i =>
        Submodule.subset_span (f i).2))
    have hJβ : IsCosupportedIn W J β := hJcos β hβ hcosA
    have hcontr : contraction (K := K) SL = St.comap ι := by
      ext a; exact Iff.rfl
    rw [hcontr] at hc1 hc2

    have hgenL : ∀ a ∈ SA, ∃ g ∈ SL, algebraMap K Ktk a = g * (uL * ∏ i, xL i ^ eL i) := by
      intro a haSA
      have hm : algebraMap K Ktk a ∈ spanIn SL (algebraMap K Ktk '' SA) :=
        Submodule.subset_span ⟨a, haSA, rfl⟩
      rw [hspan] at hm
      obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.1 hm
      exact ⟨g, g.2, by rw [← hg]; rfl⟩
    have hmonL : uL * ∏ i, xL i ^ eL i ∈ spanIn SL (algebraMap K Ktk '' SA) := by
      rw [hspan]; exact Submodule.subset_span rfl
    have hspanE : ∀ z ∈ (Submodule.span SL (algebraMap K Ktk '' SA) : Set Ktk),
        (z : E) ∈ (Submodule.span St (ι '' SA) : Set E) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact Submodule.subset_span ⟨a, ha, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        have : ((c • x : Ktk) : E) = (⟨(c : Ktk), c.2⟩ : St) • (x : E) := rfl
        rw [this]; exact Submodule.smul_mem _ _ hx
    refine ⟨SA, J, hSAfin, hSAA, hJidl, hJβ, hJeq, hc1, hc2, ⟨uL, fun i => eL i, huL, fun h => huL0 (Subtype.ext h),
      ?_, ?_, ?_⟩, ?_, ?_⟩
    · have : ((uL⁻¹ : Ktk) : E) ∈ St := huLi
      simpa using this
    · intro a haSA
      obtain ⟨g, hg, hga⟩ := hgenL a haSA
      refine ⟨g, hg, ?_⟩
      have := congrArg Subtype.val hga
      rw [hφ] at this
      simpa [xL] using this
    · have := hspanE _ hmonL
      simpa [xL] using this
    · intro h hh
      rw [← hcontr] at hh
      obtain ⟨f, hf, g, hg, hg0, hfg, u, ee, hu, hu0, hui, hgu⟩ := hO1 h hh
      refine ⟨f, hf, g, hg, hg0, hfg, u, ee, hu, fun h' => hu0 (Subtype.ext h'), ?_, ?_⟩
      · have : ((u⁻¹ : Ktk) : E) ∈ St := hui
        simpa using this
      · have := congrArg Subtype.val hgu
        rw [hφ] at this
        simpa [xL] using this
    ·
      have hloc' := isLocalization_integralClosure_of_mem_nbl A₀ hA₀ At hAt SA hSAfin SL ha
      intro z hz
      obtain ⟨a, b, haI, hbI, hbU, hab⟩ := hloc' ⟨z, hStKt' _ hz⟩ hz
      have hint : ∀ y : Ktk, y ∈ integralClosureInField (L := Ktk) (contraction (K := K) SL) →
          IsIntegral ((St.comap ι).map ι) (y : E) := by
        intro y hy
        rw [← hcontr]
        exact (Curves.LocalToGlobal.isIntegral_iff_of_embedding (algebraMap K Ktk) Ktk.val.toRingHom Subtype.val_injective ι (fun a => rfl)
          (contraction (K := K) SL) y).1 hy
      obtain ⟨hbS, hb0, hbi⟩ := hbU
      refine ⟨a, b, a.2, hint a haI, b.2, hint b hbI, fun h' => hb0 (Subtype.ext h'), ?_, ?_⟩
      · have : ((b⁻¹ : Ktk) : E) ∈ St := hbi
        simpa using this
      · have := congrArg Subtype.val hab
        simpa using this
  case frac =>
    intro x
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hfrac (x : E) x.2
    refine ⟨⟨a, hStKt' _ ha⟩, ha, ⟨b, hStKt' _ hb⟩, hb, fun h => hb0 (congrArg Subtype.val h), Subtype.ext ?_⟩
    simpa using hx
  case hCoS => intro c hc; exact hCoSt _ ((hCoL c).1 hc)
  case hxCo => intro i; exact (hCoL _).2 (hxpCo i)
  case hAtS =>
    intro z hz
    exact hAtSt ⟨z.2, hz⟩
  case h5 =>
    intro g hg
    obtain ⟨c, hc, hgc⟩ := hB5 g (hSβA hg) (fun R hR => by rw [hSβ R hR]; exact Submodule.subset_span hg)
    refine ⟨⟨c, hStKt' _ hc⟩, hc, Subtype.ext ?_⟩
    rw [hφ, hgc]
    simp [xL]
  case h5' =>
    intro c hc
    obtain ⟨hsA, hsι⟩ := hsL c hc
    rw [← hwv _ hsA, hsι]
    exact h5' _ ((hCoL c).1 hc)
  case h6 =>
    refine ⟨fun z => vt (z : E), by simpa using hvt1, fun a ha => hvt2 _ ha, fun a ha b hb => ?_, fun a ha => ?_,
      fun a ha => ?_⟩
    · simpa using hvt3 _ ha _ hb
    · obtain ⟨ha1, ha2⟩ := ha
      apply hvt4 _ ha1
      by_contra hcon
      apply ha2
      simp only [Statement.CompleteModels.IsNonunitIn, not_or, not_not] at hcon
      refine ⟨ha1, fun h => hcon.1 (by rw [h]; rfl), ?_⟩
      show ((a⁻¹ : Ktk) : E) ∈ St
      simpa using hcon.2
    · show vt (ι a) = w.v a
      rw [hvt5 _ (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩), hwv a ha]
  case h2 =>
    intro C P Pint
    have hadjSt : Algebra.adjoin k (Co : Set E) ≤ St := Algebra.adjoin_le (fun y hy => hCoSt y hy)
    have hC : ∀ z : Ktk, z ∈ C ↔ (z : E) ∈ Algebra.adjoin k (Co : Set E) := Curves.LocalToGlobal.mem_adjoin_finset_intermediateField_iff Ktk Co hCoK
    have hnon : ∀ z : Ktk, (z : E) ∈ St → (z ∉ nonUnits SL ↔ ¬ Statement.CompleteModels.IsNonunitIn (St : Set E) (z : E)) := by
      intro z hz
      constructor
      · intro h
        have hU : IsUnitIn SL z := by
          by_contra hU; exact h ⟨hz, hU⟩
        obtain ⟨-, h0, hinv⟩ := hU
        rintro (h' | h')
        · exact h0 (Subtype.ext h')
        · have hinv' : ((z⁻¹ : Ktk) : E) ∈ St := hinv
          exact h' (by simpa using hinv')
      · intro hn hmem
        apply hmem.2
        refine ⟨hz, fun h' => hn (Or.inl (by rw [h']; rfl)), ?_⟩
        show ((z⁻¹ : Ktk) : E) ∈ St
        have : (z : E)⁻¹ ∈ St := by
          by_contra hc; exact hn (Or.inr hc)
        simpa using this
    let PE : Set E := {z | ∃ a ∈ Algebra.adjoin k (Co : Set E), ∃ b ∈ Algebra.adjoin k (Co : Set E), b ≠ 0 ∧
      ¬ Statement.CompleteModels.IsNonunitIn (St : Set E) b ∧ z = a / b}
    have hPE : PE ⊆ Ktk := by
      rintro z ⟨a, ha, b, hb, -, -, rfl⟩
      exact div_mem (hStKt' _ (hadjSt ha)) (hStKt' _ (hadjSt hb))
    have hP : ∀ z : Ktk, z ∈ P ↔ (z : E) ∈ PE := by
      intro z
      constructor
      · rintro ⟨a, ha, b, hb, hb0, hbn, rfl⟩
        refine ⟨a, (hC a).1 ha, b, (hC b).1 hb, fun h => hb0 (Subtype.ext h),
          (hnon b (hadjSt ((hC b).1 hb))).1 hbn, by simp⟩
      · rintro ⟨a, ha, b, hb, hb0, hbn, hz⟩
        refine ⟨⟨a, hStKt' _ (hadjSt ha)⟩, (hC _).2 ha, ⟨b, hStKt' _ (hadjSt hb)⟩, (hC _).2 hb,
          fun h => hb0 (congrArg Subtype.val h), (hnon _ (hadjSt hb)).2 hbn, Subtype.ext ?_⟩
        simpa using hz
    have hPint : ∀ x : Ktk, x ∈ Pint ↔ (x : E) ∈ Curves.LocalToGlobal.integralOverCoordLocalization St Kt Co := by
      intro x
      have := Curves.LocalToGlobal.exists_monic_intermediateField_iff Ktk P PE hP hPE x
      constructor
      · intro hx; exact ⟨x.2, this.1 hx⟩
      · intro hx; exact this.2 hx.2
    have h1P : (1 : E) ∈ Curves.LocalToGlobal.integralOverCoordLocalization St Kt Co := by
      refine ⟨Kt.one_mem, Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, fun n => ?_, by simp⟩
      refine ⟨(Polynomial.X - Polynomial.C (1 : E)).coeff n, ?_, 1, Subalgebra.one_mem _, one_ne_zero, ?_,
        (div_one _).symm⟩
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        exact Subalgebra.sub_mem _ (by split_ifs <;> simp) (by split_ifs <;> simp)
      · simp [Statement.CompleteModels.IsNonunitIn, St.one_mem]
    have hPintSt : ∀ x ∈ Curves.LocalToGlobal.integralOverCoordLocalization St Kt Co, x ∈ St := by
      intro x hx
      have := Set.ext_iff.1 hS2 x
      exact this.2 ⟨x, hx, 1, h1P, one_ne_zero, by simp [Statement.CompleteModels.IsNonunitIn, St.one_mem], (div_one x).symm⟩
    ext z
    have hz := Set.ext_iff.1 hS2 (z : E)
    show (z : E) ∈ St ↔ _
    refine hz.trans ?_
    constructor
    · rintro ⟨a, ha, b, hb, hb0, hbn, hzab⟩
      refine ⟨⟨a, ha.1⟩, (hPint _).2 ha, ⟨b, hb.1⟩, (hPint _).2 hb, fun h => hb0 (congrArg Subtype.val h),
        (hnon _ (hPintSt _ hb)).2 hbn, Subtype.ext ?_⟩
      simpa using hzab
    · rintro ⟨a, ha, b, hb, hb0, hbn, rfl⟩
      refine ⟨a, (hPint a).1 ha, b, (hPint b).1 hb, fun h => hb0 (Subtype.ext h),
        (hnon b (hPintSt _ ((hPint b).1 hb))).1 hbn, by simp⟩
  case h3 =>
    intro c hc
    have hcE := (hCoL c).1 hc
    obtain ⟨⟨hαKt, hαint⟩, hsA, hs0, hcα, u, ee, hu, hu0, huinv, hsu⟩ := hh3 _ hcE
    have hsL' := hsL c hc
    have hαL : ((αL c : Ktk) : E) = α c := by simp only [αL, dif_pos hαKt]
    refine ⟨?_, hsL'.1, fun h => hs0 (by rw [← hsL'.2, h, map_zero]), Subtype.ext ?_, ⟨u, hStKt' _ hu⟩, ee, hu,
      fun h => hu0 (congrArg Subtype.val h), (hSL _).2 (by simpa using huinv), Subtype.ext ?_⟩
    · rw [hAtm, hαL]; exact hαint
    · rw [IntermediateField.coe_div, hαL, hφ, hsL'.2]; exact hcα
    · rw [hφ, hsL'.2, hsu]; simp [xL]
  case h4 =>
    intro σ c hc
    have hcE := (hCoL c).1 hc
    have _ : IsAlgClosure Kf E := ⟨hE, hEalg⟩
    have hjalg : ∀ r : Kf, j (algebraMap Kf Kt r) = algebraMap K Ktk (e.symm r) := fun r =>
      Subtype.ext (by show (r : E) = ι (e.symm r); rw [← he, RingEquiv.apply_symm_apply])
    let σ₁ : Kt ≃ₐ[Kf] Kt := AlgEquiv.ofRingEquiv (f := (j.trans σ.toRingEquiv).trans j.symm) (fun r => by
      apply Subtype.ext
      show ((σ (j (algebraMap Kf Kt r)) : Ktk) : E) = (r : E)
      rw [hjalg, σ.commutes, hφ, ← he, RingEquiv.apply_symm_apply])
    let σ' : E ≃ₐ[Kf] E := σ₁.liftNormal E
    have hσ' : ∀ z : Ktk, σ' (z : E) = ((σ z : Ktk) : E) := fun z => σ₁.liftNormal_commutes E ⟨z.1, z.2⟩
    rcases hh4 σ' _ hcE with h | ⟨h0, hinv, u, ee, hu, hu0, huinv, hαeq⟩
    · left; exact (hSL _).2 (by rw [← hσ']; exact h)
    · right
      have hαKt := (hh3 _ hcE).1.1
      have hαL : αL c = ⟨α c, hαKt⟩ := by simp only [αL, dif_pos hαKt]
      refine ⟨fun h => h0 (by rw [hσ', h]; rfl), (hSL _).2 ?_, ⟨u, hStKt' _ hu⟩, ee, hu,
        fun h => hu0 (congrArg Subtype.val h), (hSL _).2 (by simpa using huinv), Subtype.ext ?_⟩
      · rw [IntermediateField.coe_inv, ← hσ']; exact hinv
      · rw [← hσ', hαL]; simpa [xL] using hαeq

end Glue

end Foliation.AllRanks.Local.TowerCharts
