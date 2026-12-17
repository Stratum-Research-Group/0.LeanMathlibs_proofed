import Foliation.AllRanks.Global.Stages.LocalRingLemmas

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

section Core

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem isEtaleOver_right_cancel {A B C : Subalgebra k E} (hAB : IsEtaleOver A B) (hAC : IsEtaleOver A C) (hBC : B ≤ C) :
    IsEtaleOver B C := by
  obtain ⟨h1, e1⟩ := hAB
  obtain ⟨h2, e2⟩ := hAC
  refine ⟨hBC, ?_⟩
  letI : Algebra A B := (Subalgebra.inclusion h1).toRingHom.toAlgebra
  letI : Algebra B C := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  letI : Algebra A C := (Subalgebra.inclusion h2).toRingHom.toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := e1
  haveI := e2
  exact Algebra.Etale.of_restrictScalars A B C

theorem awayE_le_of_inv_mem {A T : Subalgebra k E} {f : E} (hA : A ≤ T) (hf : f⁻¹ ∈ T) : awayE A f ≤ T :=
  Algebra.adjoin_le (by
    rintro y (hy | hy)
    · exact hA hy
    · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hf)

set_option maxHeartbeats 1600000 in
theorem etaleOffZ_local [IsAlgClosed k] [CharZero k]
    {X Yi : Model k K} {π c : IdealSheaf k K}
    (hX : IsNormalVariety X) (hYX : ∀ R1 ∈ Yi, ∃ R2 ∈ X, Dominates R1 R2) (hYv : Yi.Nonempty → IsNormalVariety Yi)
    (hcI : IsCoherentIdeal Yi c) (hcoff : ∀ R ∈ Yi, PointOffZ K X π R → (1 : K) ∈ c R)
    (O B C : Subalgebra k E) (J : Set E) (ph s g : E) (e : ℕ)
    (hgO : g ∈ O) (hg0 : g ≠ 0) (hB : B = awayE O g) (hBn : IsNormalDomE B) (hJB : J ⊆ B) (hph : ph ∈ J)
    (hph0 : ph ≠ 0) (he : 0 < e) (hs : s ^ e = ph) (hC : C = rootChart B J ph s)
    (hB1 : ∀ p : Ideal O, p.IsPrime → ∃ R ∈ Yi, LiesOverPoint K O p R)
    (hCl : ∀ p : Ideal O, p.IsPrime → PrimeOffZ K X π O p → EtaleOverCoarseAt K Yi O (idealSet p))
    (hJO : ∀ p : Ideal O, p.IsPrime → PrimeOffZ K X π O p → ∃ u ∈ J, u ∈ O ∧ u ∉ idealSet p)
    (Q : Ideal C) (hQ : Q.IsPrime) (hoff : PrimeOffZ K X π C Q) :
    EtaleOverCoarseAt K (normalizedBlowup Yi c) C (idealSet Q) := by
  have hBase := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hmemC : ∀ x, x ∈ C ↔ x ∈ rootChart B J ph s := fun x => by rw [hC]
  have hOB : O ≤ B := hB ▸ subalgebra_le_awayE O g
  have hBC : B ≤ C := fun x hx => (hmemC x).2
    ⟨isIntegral_subalgebra_of_mem (Algebra.subset_adjoin (Or.inl hx)), IntermediateField.subset_adjoin k _ (Or.inl hx)⟩
  have hsC : s ∈ C := (hmemC s).2
    ⟨IsIntegral.of_pow he (by rw [hs]; exact isIntegral_subalgebra_of_mem (Algebra.subset_adjoin (Or.inl (hJB hph)))),
     IntermediateField.subset_adjoin k _ (Or.inr rfl)⟩
  have hdivC : ∀ f ∈ J, f / ph ∈ C := fun f hf => (hmemC _).2
    ⟨isIntegral_subalgebra_of_mem (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)),
     IntermediateField.div_mem _ (IntermediateField.subset_adjoin k _ (Or.inl (hJB hf)))
      (IntermediateField.subset_adjoin k _ (Or.inl (hJB hph)))⟩
  have hOC : O ≤ C := hOB.trans hBC
  have hp : (Q.comap (Subalgebra.inclusion hOC)).IsPrime := Ideal.comap_isPrime _ Q
  have hps : idealSet (Q.comap (Subalgebra.inclusion hOC)) = idealSet Q ∩ (O : Set E) := idealSet_comap_inclusion_eq_inter hOC Q
  have hnotp : ∀ y ∈ O, y ∉ idealSet (Q.comap (Subalgebra.inclusion hOC)) → y ∉ idealSet Q :=
    fun y hy h1 h2 => h1 (hps ▸ ⟨h2, hy⟩)
  have hdomCO := locE_dominates_locE_comap hOC Q hQ
  have hCloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (locE C Q) := (hBase.spec_iff.1 ⟨Q, hQ, rfl⟩).1
  have hS'loc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (restrictK K (locE C Q)) := isLocalSubalgebra_restrictK K hCloc
  obtain ⟨R, hRX, hlo, hπ⟩ := hoff
  have hSR : Dominates (restrictK K (locE C Q)) R := dominates_restrictK K hlo
  have hsep : ∀ R1 ∈ Yi, Dominates (restrictK K (locE C Q)) R1 → Dominates R1 R := by
    intro R1 hR1 hd
    obtain ⟨R2, hR2, hd2⟩ := hYX R1 hR1
    have := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).dom_eq hX hRX hR2 hS'loc hSR (dominates_trans_field hd hd2)
    rw [this]; exact hd2
  obtain ⟨R1, hR1, hlo1⟩ := hB1 _ hp
  have hR1R : Dominates R1 R := hsep R1 hR1 (dominates_restrictK K (dominates_trans_subalgebraE hdomCO hlo1))
  have hoffp : PrimeOffZ K X π O (Q.comap (Subalgebra.inclusion hOC)) :=
    ⟨R, hRX, dominates_trans_subalgebraE hlo1 (dominates_toE_of_dominates K hR1R), hπ⟩
  obtain ⟨A₀, hA₀, hA₀Y, h, hhO, hhp, hA₀le, hA₀et⟩ := hCl _ hp hoffp
  obtain ⟨u, huJ, huO, hup⟩ := hJO _ hp hoffp
  have hhQ : h ∉ idealSet Q := hnotp h hhO hhp
  have huQ : u ∉ idealSet Q := hnotp u huO hup
  have hhU : IsUnitIn (locE C Q) h := isUnitIn_locE_of_not_mem Q hQ (hOC hhO) hhQ
  have huU : IsUnitIn (locE C Q) u := isUnitIn_locE_of_not_mem Q hQ (hOC huO) huQ
  have hgU : IsUnitIn (locE C Q) g :=
    ⟨le_locE_self C Q (hOC hgO), hg0, le_locE_self C Q (hBC (by rw [hB]; exact inv_mem_awayE_self O g))⟩
  have hphU : IsUnitIn (locE C Q) ph := by
    refine ⟨le_locE_self C Q (hBC (hJB hph)), hph0, ?_⟩
    have e1 : u / ph * u⁻¹ = ph⁻¹ := by
      rw [div_eq_mul_inv, mul_comm u, mul_assoc, mul_inv_cancel₀ huU.2.1, mul_one]
    rw [← e1]; exact Subalgebra.mul_mem _ (le_locE_self C Q (hdivC u huJ)) huU.2.2
  have hOhloc : awayE O h ≤ locE C Q := awayE_le_of_inv_mem (hOC.trans (le_locE_self C Q)) hhU.2.2
  have hA₀S : A₀ ≤ restrictK K (locE C Q) := fun y hy => hOhloc (hA₀le ⟨y, hy, rfl⟩)
  obtain ⟨RA, ⟨hRA, hdRA⟩, -⟩ := hBase.centre hS'loc hA₀S
  have hRAY : RA ∈ Yi := hA₀Y hRA
  have hc1 : (1 : K) ∈ c RA := hcoff RA hRAY ⟨R, hRX, hsep RA hRAY hdRA, hπ⟩
  obtain ⟨S0, -, -, -, hS0⟩ := hcI A₀ hA₀ hA₀Y
  have hlocRA : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf A₀ RA := (hBase.spec_iff.1 hRA).2
  rw [hS0 RA hRA] at hc1
  obtain ⟨t, htA, htU, ht⟩ := (hBase.span_loc hlocRA).1 hc1
  rw [mul_one] at ht
  have ht0 : t ≠ 0 := htU.2.1
  obtain ⟨hA₀'ch, hA₀'spec⟩ := hBase.away_chart hA₀ htA ht0
  have hspec : spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ t) ⊆ normalizedBlowup Yi c := by
    intro R' hR'
    rw [hA₀'spec] at hR'
    obtain ⟨hR'A, hR'U⟩ := hR'
    have hR'Y : R' ∈ Yi := hA₀Y hR'A
    have ht' : t ∈ spanIn R' S0 := hBase.span_local.1 ht R' hR'A
    have h1 : (1 : K) ∈ c R' := by
      rw [hS0 R' hR'A]
      have e1 : (1 : K) = t⁻¹ * t := (inv_mul_cancel₀ ht0).symm
      rw [e1]
      exact (Submodule.span R' S0).smul_mem (⟨t⁻¹, hR'U.2.2⟩ : R') ht'
    exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.mem_normalizedBlowup_of_one_mem (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (hYv ⟨R1, hR1⟩) hcI hR'Y h1
  have htS : IsUnitIn (locE C Q) (t : E) := by
    refine ⟨hdRA.1 (hlocRA.1 htA), fun h0 => ht0 (Subtype.ext h0), ?_⟩
    have := hdRA.1 htU.2.2
    have e2 : ((t⁻¹ : K) : E) = (t : E)⁻¹ := map_inv₀ K.val t
    rw [← e2]; exact this
  obtain ⟨m, hm⟩ := (hBase.mem_away (A := O) hhO hhU.2.1).1 (hA₀le ⟨t, htA, rfl⟩)
  obtain ⟨m', hm'⟩ := (hBase.mem_away (A := O) hgO hg0).1 (show ph ∈ awayE O g by rw [← hB]; exact hJB hph)
  have htU' : IsUnitIn (locE C Q) (h ^ m * (t : E)) := isUnitIn_mul (isUnitIn_pow hhU m) htS
  have hphU' : IsUnitIn (locE C Q) (g ^ m' * ph) := isUnitIn_mul (isUnitIn_pow hgU m') hphU
  have hxO : g * h * u * (h ^ m * (t : E)) * (g ^ m' * ph) ∈ O :=
    O.mul_mem (O.mul_mem (O.mul_mem (O.mul_mem hgO hhO) huO) hm) hm'
  have hxU : IsUnitIn (locE C Q) (g * h * u * (h ^ m * (t : E)) * (g ^ m' * ph)) :=
    isUnitIn_mul (isUnitIn_mul (isUnitIn_mul (isUnitIn_mul hgU hhU) huU) htU') hphU'
  set x : E := g * h * u * (h ^ m * (t : E)) * (g ^ m' * ph) with hx
  have hx0 : x ≠ 0 := hxU.2.1
  have hxQ : x ∉ idealSet Q := fun hh => not_isUnitIn_locE_of_mem Q hQ hh hxU

  have hinvs : ∀ T : Subalgebra k E, O ≤ T → x⁻¹ ∈ T →
      g⁻¹ ∈ T ∧ h⁻¹ ∈ T ∧ (h ^ m * (t : E))⁻¹ ∈ T ∧ (g ^ m' * ph)⁻¹ ∈ T := by
    intro T hOT hxT
    have i1 : (g ^ m' * ph)⁻¹ ∈ T :=
      inv_mem_of_mul_inv_mem' (hOT (O.mul_mem (O.mul_mem (O.mul_mem hgO hhO) huO) hm))
        (isUnitIn_mul (isUnitIn_mul (isUnitIn_mul hgU hhU) huU) htU').2.1 hxT
    have i2 : (g * h * u * (h ^ m * (t : E)))⁻¹ ∈ T := inv_mem_of_mul_inv_mem (hOT hm') hphU'.2.1 hxT
    have i3 : (h ^ m * (t : E))⁻¹ ∈ T :=
      inv_mem_of_mul_inv_mem' (hOT (O.mul_mem (O.mul_mem hgO hhO) huO)) (isUnitIn_mul (isUnitIn_mul hgU hhU) huU).2.1 i2
    have i4 : (g * h * u)⁻¹ ∈ T := inv_mem_of_mul_inv_mem (hOT hm) htU'.2.1 i2
    have i5 : (g * h)⁻¹ ∈ T := inv_mem_of_mul_inv_mem (hOT huO) huU.2.1 i4
    exact ⟨inv_mem_of_mul_inv_mem (hOT hhO) hhU.2.1 i5, inv_mem_of_mul_inv_mem' (hOT hgO) hgU.2.1 i5, i3, i1⟩
  have hBB2 : B ≤ awayE B x := subalgebra_le_awayE B x
  have hOB2 : O ≤ awayE B x := hOB.trans hBB2
  obtain ⟨-, hhB2, htB2, hphB2'⟩ := hinvs (awayE B x) hOB2 (inv_mem_awayE_self B x)
  have hB2n : IsNormalDomE (awayE B x) :=
    ⟨fg_adjoin_union_singleton B x⁻¹ hBn.1, isIntClosedInFracE_awayE (isIntClosedInFracE_of_normal hBn) (hOB hxO) hx0⟩
  have hphB2 : ph ∈ awayE B x := hBB2 (hJB hph)
  have hphinv : ph⁻¹ ∈ awayE B x :=
    inv_mem_of_mul_inv_mem' (hOB2 (O.pow_mem hgO m')) (pow_ne_zero m' hg0) hphB2'
  obtain ⟨hDet, hDn⟩ := adjoinUnitRootEtaleNormal k E (awayE B x) ph s e hB2n hphB2 hphinv he hs
  have hB2D : awayE B x ≤ Algebra.adjoin k (((awayE B x : Subalgebra k E) : Set E) ∪ {s}) :=
    fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hCD : C ≤ Algebra.adjoin k (((awayE B x : Subalgebra k E) : Set E) ∪ {s}) := by
    rw [hC]
    exact rootChart_le_of_closed J ph s (isIntClosedInFracE_of_normal hDn) (hBB2.trans hB2D)
      (fun f hf => by rw [div_eq_mul_inv]; exact Subalgebra.mul_mem _ (hB2D (hBB2 (hJB hf))) (hB2D hphinv))
      (Algebra.subset_adjoin (Or.inr rfl))
  have hDeq : awayE C x = Algebra.adjoin k (((awayE B x : Subalgebra k E) : Set E) ∪ {s}) := by
    apply le_antisymm
    · exact awayE_le_of_inv_mem hCD (hB2D (inv_mem_awayE_self B x))
    · refine Algebra.adjoin_le ?_
      rintro y (hy | hy)
      · exact awayE_le_of_inv_mem (hBC.trans (subalgebra_le_awayE C x)) (inv_mem_awayE_self C x) hy
      · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact subalgebra_le_awayE C x hsC

  have hOhx : awayE (awayE O h) x = awayE B x := by
    apply le_antisymm
    · exact awayE_le_of_inv_mem (awayE_le_of_inv_mem hOB2 hhB2) (inv_mem_awayE_self B x)
    · have hOT : O ≤ awayE (awayE O h) x := (subalgebra_le_awayE O h).trans (subalgebra_le_awayE _ x)
      obtain ⟨hgT, -, -, -⟩ := hinvs _ hOT (inv_mem_awayE_self _ x)
      refine awayE_le_of_inv_mem ?_ (inv_mem_awayE_self _ x)
      rw [hB]; exact awayE_le_of_inv_mem hOT hgT
  have e2 : IsEtaleOver (awayE O h) (awayE B x) := by
    rw [← hOhx]; exact isEtaleOver_awayE (awayE O h) x (subalgebra_le_awayE O h hxO) hx0
  have eAD := isEtaleOver_trans (isEtaleOver_trans hA₀et e2) hDet
  have hmap : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ t) = awayE (Statement.mapToExtension K A₀) (t : E) := by
    unfold Statement.mapToExtension Desingularization.SemistableReduction.BirationalAlgebra.away awayE
    rw [AlgHom.map_adjoin, Set.image_union, Set.image_singleton, map_inv₀, Subalgebra.coe_map]
    rfl
  have e4 : IsEtaleOver (Statement.mapToExtension K A₀) (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ t)) := by
    rw [hmap]; exact isEtaleOver_awayE _ (t : E) ⟨t, htA, rfl⟩ (fun h0 => ht0 (Subtype.ext h0))
  have htinvD : (t : E)⁻¹ ∈ Algebra.adjoin k (((awayE B x : Subalgebra k E) : Set E) ∪ {s}) :=
    hB2D (inv_mem_of_mul_inv_mem' (hOB2 (O.pow_mem hhO m)) (pow_ne_zero m hhU.2.1) htB2)
  have hle' : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ t) ≤
      Algebra.adjoin k (((awayE B x : Subalgebra k E) : Set E) ∪ {s}) := by
    rw [hmap]
    exact awayE_le_of_inv_mem (hA₀le.trans (awayE_le_of_inv_mem (hOB2.trans hB2D) (hB2D hhB2))) htinvD
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A₀ t, hA₀'ch, hspec, x, hOC hxO, hxQ, ?_, ?_⟩
  · rw [hDeq]; exact hle'
  · rw [hDeq]; exact isEtaleOver_right_cancel e4 eAD hle'

end Core

end Foliation.AllRanks.Global.Stages

end
