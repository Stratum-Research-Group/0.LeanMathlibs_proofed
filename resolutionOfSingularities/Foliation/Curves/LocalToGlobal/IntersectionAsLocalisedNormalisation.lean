import Foliation.Curves.LocalToGlobal.BlowupModelTransport
import Foliation.Curves.LocalToGlobal.IntersectionAsLocalisedNormalisationAbstract

universe u

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels Compat.Torification GlobalStep

variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

open Classical in

theorem inf_subfield_isLocalisation_in_extension [CharZero k] (hA5 : ExistsGaloisStableBlowupOverChart.{u})
    (W : Model k K) (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β) (w : SeminormPoint k K)
    (hw : w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints)
    (A₀ : Subalgebra k K) (hA₀ : IsAffineChart A₀) (hAW : spec A₀ ⊆ W) (hcen : ∃ R ∈ spec A₀, w.HasCenter R)
    (ι : K →ₐ[k] E) (Kf : IntermediateField k E) (hKf : ∀ x : E, x ∈ Kf ↔ ∃ a : K, ι a = x)
    (hE : IsAlgClosed E) (hEalg : Algebra.IsAlgebraic Kf E)
    {nb : ℕ} (b : Fin nb → K) (beta : Fin nb → E) (hb : ∀ j, b j ∈ A₀ ∧ beta j = ι (b j))
    (hgen : ∀ f ∈ A₀, (∀ R ∈ spec A₀, f ∈ β R) → ∃ a : Fin nb → K, (∀ j, a j ∈ A₀) ∧ f = ∑ j, a j * b j)
    (wv : E → ℝ) (hwv : ∀ a ∈ A₀, wv (ι a) = w.v a)
    (Kt : IntermediateField Kf E) (St : Subalgebra k E) (Co : Finset E) {r : ℕ} (xp : Fin r → E) (α s : E → E)
    (hH : GaloisChartHypotheses (A₀.map ι) wv beta Kt St Co xp α s) (Kp : IntermediateField Kf E) (hKp : Kp ≤ Kt) :
    ((St ⊓ (Kp.restrictScalars k).toSubalgebra : Subalgebra k E) : Set E) =
      {z | ∃ a ∈ {x | x ∈ Kp ∧ ∃ p : Polynomial E, p.Monic ∧ (∀ j, p.coeff j ∈ St ∧ p.coeff j ∈ Kf) ∧ p.eval x = 0},
        ∃ b ∈ {x | x ∈ Kp ∧ ∃ p : Polynomial E, p.Monic ∧ (∀ j, p.coeff j ∈ St ∧ p.coeff j ∈ Kf) ∧ p.eval x = 0},
        ¬ Statement.CompleteModels.IsNonunitIn ((St ⊓ (Kp.restrictScalars k).toSubalgebra : Subalgebra k E) : Set E) b ∧
          z = a / b} := by
  obtain ⟨hfin, hgal, hloc, hStKt, hfrac, hCoSt, hxpCo, hic, hAtSt, hS2, hh3, hh4, hh5, vt, hvt1, hvt2, hvt3,
    hvt4, hvt5⟩ := hH
  have memKt : ∀ a : K, ι a ∈ Kt := fun a => Kt.algebraMap_mem ⟨ι a, (hKf _).2 ⟨a, rfl⟩⟩
  let Ktk : IntermediateField k E := Kt.restrictScalars k
  have hmemk : ∀ x : E, x ∈ Ktk ↔ x ∈ Kt := fun x => Iff.rfl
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
    exact ((isIntegral_iff_of_embedding (algebraMap K Ktk) Ktk.val.toRingHom Subtype.val_injective ι (fun a => rfl) A₀ x)).symm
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
  have hfracL : ∀ x : Ktk, ∃ a ∈ SL, ∃ b ∈ SL, b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hfrac (x : E) x.2
    refine ⟨⟨a, hStKt' _ ha⟩, ha, ⟨b, hStKt' _ hb⟩, hb, fun h => hb0 (congrArg Subtype.val h), Subtype.ext ?_⟩
    simpa using hx
  have hAtSL : At ≤ SL := by
    intro z hz
    exact hAtSt ⟨z.2, hz⟩
  have key := hA5 k K W hW β hβ w hw A₀ hA₀ hAW hcen Ktk At hAt SL hlocL hfracL CoL r xL αL sL ?hCoS ?hxCo hicL
    hAtSL ?h2 ?h3 ?h4 ?h5 ?h6
  · obtain ⟨Jt, J, -, -, hJst, -, -, -, ha, -, -, -, -⟩ := key
    have := hlocL
    have := hicL

    have hAtC : ∀ x ∈ At, IsIntegral (intersectionWithBase (K := K) SL) x := by
      intro x hx
      obtain ⟨p, hpm, hpc, hp0⟩ := (Set.ext_iff.1 hAt x).1 hx
      refine (isIntegral_subalgebra_iff_exists_monic _ x).2 ⟨p.map (algebraMap K Ktk), hpm.map _, fun j => ?_, ?_⟩
      · rw [Polynomial.coeff_map]
        refine mem_intersectionWithBase.2 ⟨?_, ⟨_, rfl⟩⟩
        show ι (p.coeff j) ∈ St
        exact hAtSt ⟨memKt _, isIntegral_algebraMap (R := A₀.map ι)
          (x := ⟨ι (p.coeff j), Subalgebra.mem_map.2 ⟨_, hpc j, rfl⟩⟩)⟩
      · rw [Polynomial.eval_map]; exact hp0
    let KpL : IntermediateField K Ktk :=
      { carrier := {x | (x : E) ∈ Kp}
        mul_mem' := fun {a b} ha hb => Kp.mul_mem ha hb
        one_mem' := Kp.one_mem
        add_mem' := fun {a b} ha hb => Kp.add_mem ha hb
        zero_mem' := Kp.zero_mem
        algebraMap_mem' := fun a => by
          show ι a ∈ Kp
          exact Kp.algebraMap_mem ⟨ι a, (hKf _).2 ⟨a, rfl⟩⟩
        inv_mem' := fun x hx => by
          show ((x⁻¹ : Ktk) : E) ∈ Kp
          rw [IntermediateField.coe_inv]; exact Kp.inv_mem hx }
    obtain ⟨hint, hmain⟩ := inf_subfield_isLocalisedNormalisation SL At hfracL hAtSL hAtC Jt hJst ha KpL

    let PE : Set E := {z | z ∈ St ∧ z ∈ Kf}
    have hPE : PE ⊆ Ktk := fun z hz => Kt.algebraMap_mem ⟨z, hz.2⟩
    have hP : ∀ z : Ktk, z ∈ ((intersectionWithBase (K := K) SL : Subalgebra k Ktk) : Set Ktk) ↔ (z : E) ∈ PE := by
      intro z
      rw [SetLike.mem_coe, mem_intersectionWithBase]
      constructor
      · rintro ⟨hz, a, rfl⟩
        exact ⟨hz, (hKf _).2 ⟨a, rfl⟩⟩
      · rintro ⟨hz, hzK⟩
        obtain ⟨a, ha⟩ := (hKf _).1 hzK
        exact ⟨hz, a, Subtype.ext ha⟩
    have hintE : ∀ y : Ktk, IsIntegral (intersectionWithBase (K := K) SL) y ↔
        ∃ p : Polynomial E, p.Monic ∧ (∀ j, p.coeff j ∈ St ∧ p.coeff j ∈ Kf) ∧ p.eval (y : E) = 0 := by
      intro y
      rw [isIntegral_subalgebra_iff_exists_monic]
      exact exists_monic_intermediateField_iff Ktk _ PE hP hPE y
    ext z
    constructor
    · intro hz
      obtain ⟨hzS, hzK⟩ := Algebra.mem_inf.1 hz
      have hzKt : z ∈ Ktk := hKp hzK
      obtain ⟨a, bb, haK, haI, hbK, hbI, hbU, hab⟩ := hmain ⟨z, hzKt⟩ hzS hzK
      refine ⟨a, ⟨haK, (hintE a).1 haI⟩, bb, ⟨hbK, (hintE bb).1 hbI⟩, ?_, ?_⟩
      · rintro (h | h)
        · exact hbU.2.1 (Subtype.ext h)
        · apply h
          refine Algebra.mem_inf.2 ⟨?_, ?_⟩
          · have := hbU.2.2
            rw [hSL, IntermediateField.coe_inv] at this; exact this
          · show (bb : E)⁻¹ ∈ Kp; exact Kp.inv_mem hbK
      · have := congrArg Subtype.val hab
        rw [IntermediateField.coe_div] at this; exact this
    · rintro ⟨a, ⟨haK, haP⟩, bb, -, hbn, rfl⟩
      have haKt : a ∈ Ktk := hKp haK
      have haS : a ∈ St := (hSL ⟨a, haKt⟩).1 (hint _ ((hintE ⟨a, haKt⟩).2 haP))
      have hbinv : bb⁻¹ ∈ (St ⊓ (Kp.restrictScalars k).toSubalgebra : Subalgebra k E) := by
        by_contra h; exact hbn (Or.inr h)
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (Algebra.mem_inf.2 ⟨haS, haK⟩) hbinv
  case hCoS => intro c hc; exact hCoSt _ ((hCoL c).1 hc)
  case hxCo => intro i; exact (hCoL _).2 (hxpCo i)
  case h5 =>
    intro f hf hβf
    obtain ⟨a, haA, hfa⟩ := hgen f hf hβf
    choose cj hcj hbeta using hh5
    have hιa : ∀ i, ι (a i) ∈ St := fun i =>
      hAtSt ⟨memKt _, isIntegral_algebraMap (R := A₀.map ι) (x := ⟨ι (a i), Subalgebra.mem_map.2 ⟨a i, haA i, rfl⟩⟩)⟩
    have hc : ∑ i, ι (a i) * cj i ∈ St := Subalgebra.sum_mem _ (fun i _ => Subalgebra.mul_mem _ (hιa i) (hcj i))
    refine ⟨⟨_, hStKt' _ hc⟩, hc, Subtype.ext ?_⟩
    rw [hφ, hfa, map_sum]
    simp only [map_mul, IntermediateField.coe_mul, IntermediateField.coe_prod]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← (hb i).2, hbeta i]
    ring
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
    have hC : ∀ z : Ktk, z ∈ C ↔ (z : E) ∈ Algebra.adjoin k (Co : Set E) := mem_adjoin_finset_intermediateField_iff Ktk Co hCoK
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
    have hPint : ∀ x : Ktk, x ∈ Pint ↔ (x : E) ∈ integralOverCoordLocalization St Kt Co := by
      intro x
      have := exists_monic_intermediateField_iff Ktk P PE hP hPE x
      constructor
      · intro hx; exact ⟨x.2, this.1 hx⟩
      · intro hx; exact this.2 hx.2
    have h1P : (1 : E) ∈ integralOverCoordLocalization St Kt Co := by
      refine ⟨Kt.one_mem, Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, fun n => ?_, by simp⟩
      refine ⟨(Polynomial.X - Polynomial.C (1 : E)).coeff n, ?_, 1, Subalgebra.one_mem _, one_ne_zero, ?_,
        (div_one _).symm⟩
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        exact Subalgebra.sub_mem _ (by split_ifs <;> simp) (by split_ifs <;> simp)
      · simp [Statement.CompleteModels.IsNonunitIn, St.one_mem]
    have hPintSt : ∀ x ∈ integralOverCoordLocalization St Kt Co, x ∈ St := by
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
    have hex : ∃ a : K, a ∈ A₀ ∧ ι a = s c := by
      obtain ⟨a, ha, has⟩ := Subalgebra.mem_map.1 hsA; exact ⟨a, ha, has⟩
    have hsL : sL c ∈ A₀ ∧ ι (sL c) = s c := by
      simp only [sL, dif_pos hex]; exact hex.choose_spec
    have hαL : ((αL c : Ktk) : E) = α c := by simp only [αL, dif_pos hαKt]
    refine ⟨?_, hsL.1, fun h => hs0 (by rw [← hsL.2, h, map_zero]), Subtype.ext ?_, ⟨u, hStKt' _ hu⟩, ee, hu,
      fun h => hu0 (congrArg Subtype.val h), (hSL _).2 (by simpa using huinv), Subtype.ext ?_⟩
    · rw [hAtm, hαL]; exact hαint
    · rw [IntermediateField.coe_div, hαL, hφ, hsL.2]; exact hcα
    · rw [hφ, hsL.2, hsu]; simp [xL]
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

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels Compat.Torification GlobalStep

variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

theorem intersectionIsLocalizationOfNormalization_of_existsGaloisStableBlowupOverChart [CharZero k] (hA5 : ExistsGaloisStableBlowupOverChart.{u})
    (W : Model k K) (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β) (w : SeminormPoint k K)
    (hw : w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints)
    {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (ι : K →ₐ[k] E) (A₀ : Subalgebra k K) (b : Fin Ch.numIdealGenerators → K)
    (hS : S.IsStandard) (hK : ∀ x : E, x ∈ S.functionField ↔ ∃ a : K, ι a = x)
    (hA₀ : IsAffineChart A₀) (hAW : spec A₀ ⊆ W) (hcen : ∃ R ∈ spec A₀, w.HasCenter R) (hSA : S.affineRing = A₀.map ι)
    (hwv : ∀ a ∈ A₀, ‖S.residueEval (ι a)‖ = w.v a)
    (hb : ∀ j, b j ∈ A₀ ∧ (∀ R ∈ spec A₀, b j ∈ β R) ∧ Ch.idealGenerators j = ι (b j))
    (hgen : ∀ f ∈ A₀, (∀ R ∈ spec A₀, f ∈ β R) →
      ∃ a : Fin Ch.numIdealGenerators → K, (∀ j, a j ∈ A₀) ∧ f = ∑ j, a j * b j)
    (hB4 : ExistsGoodModel S Ch) : IntersectionIsLocalizationOfNormalization S Ch := by
  intro Cq hCq c s0 M γT hCM hMB hC4 hkap
  obtain ⟨⟨Co, α, s, -, hH⟩, -, -, -, hVG⟩ := hB4 Cq hCq c s0 M γT hCM hMB hC4 hkap
  rw [hSA] at hH
  have hStKt : (S.chartInterKummer c (S.scaleExponent s0 M) : Set E) ⊆ S.kummerExtension c := hH.2.2.2.1
  dsimp only [StrictHenselianSetting.HasGoodParametersAtCenter] at hVG
  obtain ⟨-, -, hroots, -⟩ := hVG
  have hKp : S.rootsSubfield c (S.scaleExponent s0 M) ≤ S.kummerExtension c := by
    unfold StrictHenselianSetting.rootsSubfield
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | hx)
    · exact hStKt (Algebra.mem_inf.1 (hroots i).1).1
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl hx)))
  exact inf_subfield_isLocalisation_in_extension hA5 W hW β hβ w hw A₀ hA₀ hAW hcen ι S.functionField hK hS.isAlgClosed hS.isAlgebraic b Ch.idealGenerators
    (fun j => ⟨(hb j).1, (hb j).2.2⟩) hgen (fun a => ‖S.residueEval a‖) hwv (S.kummerExtension c) (S.chartInterKummer c (S.scaleExponent s0 M)) Co
    (S.chartMonomialCoord c) α s hH (S.rootsSubfield c (S.scaleExponent s0 M)) hKp

end Foliation.Curves.LocalToGlobal
