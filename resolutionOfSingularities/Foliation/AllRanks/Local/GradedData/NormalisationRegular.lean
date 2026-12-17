import Foliation.AllRanks.Local.GradedData.NormalisationLocalEssEtale
import Foliation.Curves.LocalToGlobal.EssentiallyEtaleFacts
import Foliation.Algebra.FaithfullyFlatDescent
import Foliation.Curves.Local.Uniformization.DerivationCotangentLinearPart

universe u

namespace Foliation.AllRanks.Local.GradedData

open IsLocalRing Curves.LocalToGlobal Polynomial

section State4

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (O : Subalgebra k K)
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
  (P : KummerGradedState k K O L)

theorem exists_div_eq_of_mem_adjoin_roots (hfrac : ∀ x : K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) (B : Subring L)
    (hO : ∀ a ∈ O, algebraMap K L a ∈ B) (hn : ∀ i, P.n i ∈ B) {x : L}
    (hx : x ∈ IntermediateField.adjoin K (Set.range P.n)) :
    ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b := by
  let T : IntermediateField K L :=
    { carrier := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0, by
          rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, B.one_mem, 1, B.one_mem, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
          mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
      zero_mem' := ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => by
        obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac c
        exact ⟨algebraMap K L a, hO a ha, algebraMap K L b, hO b hb, (_root_.map_ne_zero _).mpr hb0, by
          rw [map_div₀]⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }
  have hle : IntermediateField.adjoin K (Set.range P.n) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y ⟨i, rfl⟩
    exact ⟨P.n i, hn i, 1, B.one_mem, one_ne_zero, by simp⟩
  exact hle hx

end State4

section State5

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (O : Subalgebra k K)
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
  (P : KummerGradedState k K O L)

theorem ringKrullDim_normalLocalRing_le_osh [IsLocalRing O] [IsNoetherianRing O] [IsIntegrallyClosed O]
    (hfrac : ∀ x : K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) :
    ringKrullDim P.normalLocalRing ≤ ringKrullDim (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n) := by
  classical
  let OL := O.map (IsScalarTower.toAlgHom k K L)
  let Os := kummerIntegralClosure K OL P.n
  have hOLOs : ∀ x ∈ OL, x ∈ Os := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Subalgebra.mem_map.mp hx
    exact mem_kummerIntegralClosure.mpr ⟨IntermediateField.algebraMap_mem _ _, isIntegral_algebraMap (x := (⟨_, hx⟩ : OL))⟩
  obtain ⟨M, hMmax, hOtM⟩ := P.normalLocalRing_eq_localization
  let IC := integralClosure OL L
  have hICOt : ∀ x : IC, (x : L) ∈ P.normalLocalRing := fun x => mem_normalLocalRing_of_isIntegral O P x.2
  let jIC : IC →+* P.normalLocalRing :=
    { toFun := fun x => ⟨x, hICOt x⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hMne : ∀ b : IC, b ∉ M → (b : L) ≠ 0 := fun b hb h0 => hb (by
    have : b = 0 := Subtype.ext h0
    rw [this]; exact M.zero_mem)

  have h1 : ringKrullDim P.normalLocalRing ≤ ringKrullDim IC := by
    refine Order.krullDim_le_of_strictMono (fun Q => PrimeSpectrum.comap jIC Q) ?_
    intro Q1 Q2 hQ
    refine lt_of_le_of_ne (fun x hx => ?_) (fun heq => ?_)
    · exact (hQ.le hx : _)
    · obtain ⟨y, hy2, hy1⟩ := SetLike.exists_of_lt (show Q1.asIdeal < Q2.asIdeal from hQ)
      have hy : (y : L) ∈ (P.normalLocalRing : Set L) := y.2
      rw [hOtM] at hy
      obtain ⟨a, b, hb, hyab⟩ := hy
      have hbinv : ((b : L))⁻¹ ∈ P.normalLocalRing := by
        have : ((b : L))⁻¹ ∈ (P.normalLocalRing : Set L) := by rw [hOtM]; exact ⟨1, b, hb, by simp⟩
        exact this
      have hya : jIC a = y * jIC b := Subtype.ext (by
        show (a : L) = (y : L) * (b : L)
        rw [hyab, div_mul_cancel₀ _ (hMne b hb)])
      have ha2 : a ∈ (PrimeSpectrum.comap jIC Q2).asIdeal := by
        show jIC a ∈ Q2.asIdeal
        rw [hya]; exact Q2.asIdeal.mul_mem_right _ hy2
      have ha1 : a ∈ (PrimeSpectrum.comap jIC Q1).asIdeal := by
        have h := congrArg PrimeSpectrum.asIdeal heq
        simp only at h
        rw [h]; exact ha2
      apply hy1
      have : y = jIC a * ⟨_, hbinv⟩ := Subtype.ext (by
        show (y : L) = (a : L) * ((b : L))⁻¹
        rw [hyab, div_eq_mul_inv])
      rw [this]
      exact Q1.asIdeal.mul_mem_right _ ha1

  let toICs : Os →+* IC :=
    { toFun := fun z => ⟨z, (mem_kummerIntegralClosure.mp z.2).2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra Os IC := toICs.toAlgebra
  haveI : Algebra.IsIntegral Os IC := by
    constructor
    intro w
    have h1 : IsIntegral Os (w : L) := IsIntegral.map_of_comp_eq
      ({ toFun := fun z => ⟨z, hOLOs _ z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
         map_zero' := rfl, map_add' := fun _ _ => rfl } : OL →+* Os) (RingHom.id L) (by ext z; rfl) w.2
    let v : IC →ₐ[Os] L := { IC.val.toRingHom with commutes' := fun _ => rfl }
    exact (isIntegral_algHom_iff v Subtype.val_injective).mp h1
  letI : CommRing Os := Os.toCommRing
  letI : CommRing IC := IC.toCommRing
  let aOI : Algebra Os IC := inferInstance
  letI : Algebra Os IC := aOI
  letI : SMul Os IC := aOI.toSMul
  letI : Module Os IC := aOI.toModule
  haveI : FaithfulSMul Os IC := (faithfulSMul_iff_algebraMap_injective Os IC).mpr (fun a b hab =>
    Subtype.val_injective (congrArg (fun z : IC => (z : L)) hab))
  rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.ringKrullDim_eq_of_isIntegral Os IC] at h1
  exact h1

end State5

theorem maximalIdealOf_eq_maximalIdeal {k L : Type*} [Field k] [Field L] [Algebra k L] (S : Subalgebra k L) [IsLocalRing S] :
    Statement.CompleteModels.maximalIdealOf k S = maximalIdeal S := by
  apply le_antisymm
  · rw [Statement.CompleteModels.maximalIdealOf, Ideal.span_le]
    intro x hx
    exact (mem_maximalIdeal_iff_inv_not_mem S x).mpr hx
  · intro x hx
    exact Ideal.subset_span ((mem_maximalIdeal_iff_inv_not_mem S x).mp hx)

theorem kummerGradedState_osh_regular_essentiallyEtale {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (O : Subalgebra k K) [IsLocalRing O]
    [IsNoetherianRing O] [IsIntegrallyClosed O] (hfrac : ∀ x : K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b)
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (P : KummerGradedState k K O L) :
      ∃ (_ : IsRegularLocalRing (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n)),
        ringKrullDim (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n) = ringKrullDim O ∧
        IsIntegrallyClosed (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n) ∧
        ∃ hle : kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n ≤ P.normalLocalRing,
          IsLocalHom (Subalgebra.inclusion hle).toRingHom ∧
          @Algebra.EssentiallyEtale (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n) P.normalLocalRing _ _
            (Subalgebra.inclusion hle).toRingHom.toAlgebra ∧
          (∀ x ∈ P.normalLocalRing, x ∈ IntermediateField.adjoin K (Set.range P.n) →
            x ∈ kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n) ∧
          ∃ hn : ∀ i, P.n i ∈ kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n,
            (∀ i, (⟨P.n i, hn i⟩ : kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n) ∈
              maximalIdeal (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n)) ∧
            ∀ c : Fin P.r → kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n,
              (∑ i, c i * ⟨P.n i, hn i⟩) ∈ maximalIdeal (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n) ^ 2 →
              ∀ i, c i ∈ maximalIdeal (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.n) := by
  classical
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨hnoeth, hic, hdim⟩ := osh_noetherian_normal_dim O P hfrac
  obtain ⟨hle, hlh, hess⟩ := normalLocalRing_essentiallyEtale_over_osh O P hfrac
  obtain ⟨hloc, -⟩ := osh_isLocalRing_le_normalLocalRing O P hfrac
  let OL := O.map (IsScalarTower.toAlgHom k K L)
  let Os := kummerIntegralClosure K OL P.n
  haveI := hnoeth
  haveI := hloc
  haveI := hic
  haveI := P.isRegularLocalRing
  letI : Algebra Os P.normalLocalRing := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap Os P.normalLocalRing) := hlh
  obtain ⟨hflat, hmm, -⟩ := flatUnramifiedOfEssEtaleLocal Os P.normalLocalRing hess
  haveI := hflat
  haveI : Module.FaithfullyFlat Os P.normalLocalRing := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hOLOs : ∀ x ∈ OL, x ∈ Os := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Subalgebra.mem_map.mp hx
    exact mem_kummerIntegralClosure.mpr ⟨IntermediateField.algebraMap_mem _ _, isIntegral_algebraMap (x := (⟨_, hx⟩ : OL))⟩
  have hnOs : ∀ i, P.n i ∈ Os := fun i => by
    obtain ⟨g, hg, hgn⟩ := P.pow_eq_base i
    refine mem_kummerIntegralClosure.mpr ⟨IntermediateField.subset_adjoin K _ (Set.mem_range_self i), ?_⟩
    refine IsIntegral.of_pow (by have := P.one_le_m; omega : 0 < P.m) ?_
    rw [hgn]; exact isIntegral_algebraMap (x := (⟨_, Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩⟩ : OL))

  have hG7 : ∀ x ∈ P.normalLocalRing, x ∈ IntermediateField.adjoin K (Set.range P.n) → x ∈ Os := by
    intro x hx hxF
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_div_eq_of_mem_adjoin_roots O P hfrac Os.toSubring
      (fun a ha => hOLOs _ (Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩)) hnOs hxF
    have hdvd : algebraMap Os P.normalLocalRing ⟨b, hb⟩ ∣ algebraMap Os P.normalLocalRing ⟨a, ha⟩ :=
      ⟨⟨a / b, hx⟩, Subtype.ext (by show a = b * (a / b); field_simp)⟩
    obtain ⟨c, hc⟩ := (Algebra.faithfullyFlatDescentDivisibilityIdeals Os P.normalLocalRing).1 ⟨a, ha⟩ ⟨b, hb⟩ hdvd
    have hca : a = b * (c : L) := congrArg Subtype.val hc
    have : a / b = (c : L) := by rw [hca]; field_simp
    rw [this]; exact c.2

  have hfin : Module.finrank (ResidueField P.normalLocalRing) (CotangentSpace P.normalLocalRing) =
      Module.finrank (ResidueField Os) (CotangentSpace Os) := by
    rw [← (Curves.Local.Uniformization.cotangentBaseChangeEquiv (S := Os) (R := P.normalLocalRing) hmm).finrank_eq,
      Module.finrank_baseChange]
  have hOt_dim : ((Module.finrank (ResidueField P.normalLocalRing) (CotangentSpace P.normalLocalRing) : ℕ) : WithBot ℕ∞) =
      ringKrullDim P.normalLocalRing := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := P.normalLocalRing)).mp P.isRegularLocalRing
  have hle_dim := ringKrullDim_normalLocalRing_le_osh O P hfrac
  have hreg : IsRegularLocalRing Os := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, ← hfin, hOt_dim]
    exact hle_dim

  have hnm : ∀ i, (⟨P.n i, hnOs i⟩ : Os) ∈ maximalIdeal Os := by
    intro i
    rw [mem_maximalIdeal_iff_inv_not_mem]
    rcases (P.root_mem_nonunit i).2 with h | h
    · left; exact h
    · right; exact fun h' => h (hle h')
  have hcrit : ∀ c : Fin P.r → Os, (∑ i, c i * ⟨P.n i, hnOs i⟩) ∈ maximalIdeal Os ^ 2 →
      ∀ i, c i ∈ maximalIdeal Os := by
    intro c hc i
    have h1 : algebraMap Os P.normalLocalRing (∑ i, c i * ⟨P.n i, hnOs i⟩) ∈ maximalIdeal P.normalLocalRing ^ 2 := by
      rw [← hmm, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hc
    have hOt2 : (∑ i, (c i : L) * P.n i) ∈ Curves.GlobalStep.maximalIdealSqSet P.normalLocalRing := by
      refine ⟨algebraMap Os P.normalLocalRing (∑ i, c i * ⟨P.n i, hnOs i⟩), ?_, ?_⟩
      · show _ ∈ ((Statement.CompleteModels.maximalIdealOf k P.normalLocalRing ^ 2 : Ideal P.normalLocalRing) : Set P.normalLocalRing)
        rw [maximalIdealOf_eq_maximalIdeal]; exact h1
      · simp; rfl
    have h2 := P.roots_independent_mod_sq (fun i => (c i : L)) (fun i => hle (c i).2) hOt2 i
    rw [mem_maximalIdeal_iff_inv_not_mem]
    rcases h2 with h | h
    · left; exact h
    · right; exact fun h' => h (hle h')
  exact ⟨hreg, hdim, hic, hle, hlh, hess, hG7, hnOs, hnm, hcrit⟩

end Foliation.AllRanks.Local.GradedData
