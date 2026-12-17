import Foliation.Curves.LocalToGlobal.KummerNormalizationEtale
import Foliation.Curves.LocalToGlobal.EssentiallyEtaleFacts
import Foliation.Algebra.FaithfullyFlatDescent
import Foliation.Curves.Local.Uniformization.DerivationCotangentLinearPart

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing LocalToGlobal Polynomial

section State4

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (O : Subalgebra k K)
  {D : Derivation k K K} {l fπ : K} {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
  (P : KummerCoverData k K O D l fπ L)

theorem exists_div_eq_of_mem_adjoin_kummerRoots (hfrac : ∀ x : K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) (B : Subring L)
    (hO : ∀ a ∈ O, algebraMap K L a ∈ B) (hn : ∀ i, P.roots i ∈ B) {x : L}
    (hx : x ∈ IntermediateField.adjoin K (Set.range P.roots)) :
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
  have hle : IntermediateField.adjoin K (Set.range P.roots) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y ⟨i, rfl⟩
    exact ⟨P.roots i, hn i, 1, B.one_mem, one_ne_zero, by simp⟩
  exact hle hx

end State4

section State5

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (O : Subalgebra k K)
  {D : Derivation k K K} {l fπ : K} {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
  (P : KummerCoverData k K O D l fπ L)

theorem ringKrullDim_Ot_le_kummerIntegralClosure [IsLocalRing O] [IsNoetherianRing O] [IsIntegrallyClosed O]
    (hfrac : ∀ x : K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) :
    ringKrullDim P.normalization ≤ ringKrullDim (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots) := by
  classical
  let OL := O.map (IsScalarTower.toAlgHom k K L)
  let Os := kummerIntegralClosure K OL P.roots
  have hOLOs : ∀ x ∈ OL, x ∈ Os := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Subalgebra.mem_map.mp hx
    exact mem_kummerIntegralClosure.mpr ⟨IntermediateField.algebraMap_mem _ _, isIntegral_algebraMap (x := (⟨_, hx⟩ : OL))⟩
  obtain ⟨M, hMmax, hOtM⟩ := P.normalization_spec
  let IC := integralClosure OL L
  have hICOt : ∀ x : IC, (x : L) ∈ P.normalization := fun x => mem_Ot_of_isIntegral_over_base O P x.2
  let jIC : IC →+* P.normalization :=
    { toFun := fun x => ⟨x, hICOt x⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hMne : ∀ b : IC, b ∉ M → (b : L) ≠ 0 := fun b hb h0 => hb (by
    have : b = 0 := Subtype.ext h0
    rw [this]; exact M.zero_mem)

  have h1 : ringKrullDim P.normalization ≤ ringKrullDim IC := by
    refine Order.krullDim_le_of_strictMono (fun Q => PrimeSpectrum.comap jIC Q) ?_
    intro Q1 Q2 hQ
    refine lt_of_le_of_ne (fun x hx => ?_) (fun heq => ?_)
    · exact (hQ.le hx : _)
    · obtain ⟨y, hy2, hy1⟩ := SetLike.exists_of_lt (show Q1.asIdeal < Q2.asIdeal from hQ)
      have hy : (y : L) ∈ (P.normalization : Set L) := y.2
      rw [hOtM] at hy
      obtain ⟨a, b, hb, hyab⟩ := hy
      have hbinv : ((b : L))⁻¹ ∈ P.normalization := by
        have : ((b : L))⁻¹ ∈ (P.normalization : Set L) := by rw [hOtM]; exact ⟨1, b, hb, by simp⟩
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

theorem kummerIntegralClosureRegular : KummerIntegralClosureRegular.{u} := by
  intro k K _ _ _ _ O _ _ _ hfrac D l fπ L _ _ _ _ P
  classical
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨hnoeth, hic, hdim⟩ := kummerIntegralClosure_noetherian_normal_dim O P hfrac
  obtain ⟨hle, hlh, hess⟩ := essentiallyEtale_Ot_over_kummerIntegralClosure O P hfrac
  obtain ⟨hloc, -⟩ := isLocalRing_kummerIntegralClosure_and_le_Ot O P hfrac
  let OL := O.map (IsScalarTower.toAlgHom k K L)
  let Os := kummerIntegralClosure K OL P.roots
  haveI := hnoeth
  haveI := hloc
  haveI := hic
  haveI := P.normalization_isRegular
  letI : Algebra Os P.normalization := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap Os P.normalization) := hlh
  obtain ⟨hflat, hmm, -⟩ := flatUnramifiedOfEssEtaleLocal Os P.normalization hess
  haveI := hflat
  haveI : Module.FaithfullyFlat Os P.normalization := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hOLOs : ∀ x ∈ OL, x ∈ Os := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Subalgebra.mem_map.mp hx
    exact mem_kummerIntegralClosure.mpr ⟨IntermediateField.algebraMap_mem _ _, isIntegral_algebraMap (x := (⟨_, hx⟩ : OL))⟩
  have hnOs : ∀ i, P.roots i ∈ Os := fun i => by
    obtain ⟨g, hg, hgn⟩ := P.roots_pow_mem i
    refine mem_kummerIntegralClosure.mpr ⟨IntermediateField.subset_adjoin K _ (Set.mem_range_self i), ?_⟩
    refine IsIntegral.of_pow (by have := P.one_le_exponent; omega : 0 < P.exponent) ?_
    rw [hgn]; exact isIntegral_algebraMap (x := (⟨_, Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩⟩ : OL))

  have hG7 : ∀ x ∈ P.normalization, x ∈ IntermediateField.adjoin K (Set.range P.roots) → x ∈ Os := by
    intro x hx hxF
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_div_eq_of_mem_adjoin_kummerRoots O P hfrac Os.toSubring
      (fun a ha => hOLOs _ (Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩)) hnOs hxF
    have hdvd : algebraMap Os P.normalization ⟨b, hb⟩ ∣ algebraMap Os P.normalization ⟨a, ha⟩ :=
      ⟨⟨a / b, hx⟩, Subtype.ext (by show a = b * (a / b); field_simp)⟩
    obtain ⟨c, hc⟩ := (Algebra.faithfullyFlatDescentDivisibilityIdeals Os P.normalization).1 ⟨a, ha⟩ ⟨b, hb⟩ hdvd
    have hca : a = b * (c : L) := congrArg Subtype.val hc
    have : a / b = (c : L) := by rw [hca]; field_simp
    rw [this]; exact c.2

  have hfin : Module.finrank (ResidueField P.normalization) (CotangentSpace P.normalization) =
      Module.finrank (ResidueField Os) (CotangentSpace Os) := by
    rw [← (Local.Uniformization.cotangentBaseChangeEquiv (S := Os) (R := P.normalization) hmm).finrank_eq,
      Module.finrank_baseChange]
  have hOt_dim : ((Module.finrank (ResidueField P.normalization) (CotangentSpace P.normalization) : ℕ) : WithBot ℕ∞) =
      ringKrullDim P.normalization := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := P.normalization)).mp P.normalization_isRegular
  have hle_dim := ringKrullDim_Ot_le_kummerIntegralClosure O P hfrac
  have hreg : IsRegularLocalRing Os := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, ← hfin, hOt_dim]
    exact hle_dim

  have hnm : ∀ i, (⟨P.roots i, hnOs i⟩ : Os) ∈ maximalIdeal Os := by
    intro i
    rw [mem_maximalIdeal_iff_inv_not_mem]
    rcases (P.roots_mem_nonunit i).2 with h | h
    · left; exact h
    · right; exact fun h' => h (hle h')
  have hcrit : ∀ c : Fin P.numRoots → Os, (∑ i, c i * ⟨P.roots i, hnOs i⟩) ∈ maximalIdeal Os ^ 2 →
      ∀ i, c i ∈ maximalIdeal Os := by
    intro c hc i
    have h1 : algebraMap Os P.normalization (∑ i, c i * ⟨P.roots i, hnOs i⟩) ∈ maximalIdeal P.normalization ^ 2 := by
      rw [← hmm, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hc
    have hOt2 : (∑ i, (c i : L) * P.roots i) ∈ GlobalStep.maximalIdealSqSet P.normalization := by
      refine ⟨algebraMap Os P.normalization (∑ i, c i * ⟨P.roots i, hnOs i⟩), ?_, ?_⟩
      · show _ ∈ ((Statement.CompleteModels.maximalIdealOf k P.normalization ^ 2 : Ideal P.normalization) : Set P.normalization)
        rw [maximalIdealOf_eq_maximalIdeal]; exact h1
      · simp; rfl
    have h2 := P.roots_independent_mod_sq (fun i => (c i : L)) (fun i => hle (c i).2) hOt2 i
    rw [mem_maximalIdeal_iff_inv_not_mem]
    rcases h2 with h | h
    · left; exact h
    · right; exact fun h' => h (hle h')
  exact ⟨hreg, hdim, hic, hle, hlh, hess, hG7, hnOs, hnm, hcrit⟩

end Foliation.Curves.LocalToGlobal
