import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ImageSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceQuotientNormalDomain
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.EtaleMaps
import Desingularization.SemistableReduction.SeriesFamilies.IntegralElementsEtale
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialResidues
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

variable {kk : Type u} [Field kk] {g : RankOneBase kk}
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ} {z : Fin s → L.FormField}

theorem exists_torusPoint_residue_eq_const_mul_monomial (hCh : ExistsCharacterOfQuasiMultiplicative.{u}) {A' ξ : Subalgebra L.valuation.integer L.FormField} (hPA : logChartAlgebra L t e z ≤ A') (hAξ : A' ≤ ξ) (hv : IsInClosedFiber L ξ)
    {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'} (hρ : IsResidueMap L ξ ρ) {r' : ℕ} (lam : (Fin r → ℤ) → (Fin r' → ℤ))
    (Q : AddSubmonoid (Fin r' → ℤ)) (hQcl : AddSubgroup.closure (Q : Set (Fin r' → ℤ)) = ⊤)
    (hlamS : ∀ a ∈ Q, ∃ q ∈ unitFace L t e ξ, lam q.2 = a)
    (hlamA : ∀ q ∈ unitFace L t e ξ, ∀ q' ∈ unitFace L t e ξ, lam (q.2 + q'.2) = lam q.2 + lam q'.2)
    (hlamI : ∀ q ∈ unitFace L t e ξ, ∀ q' ∈ unitFace L t e ξ, lam q.2 = lam q'.2 → q.2 = q'.2) (hlamQ : ∀ q ∈ unitFace L t e ξ, lam q.2 ∈ Q) :
    ∃ eb : Fin r' → K'ˣ, ∀ q ∈ unitFace L t e ξ, ∀ x : ξ, (x : L.FormField) = monomialTerm e q →
      ∃ κ : kk, κ ≠ 0 ∧ ρ x = algebraMap kk K' κ * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb (lam q.2) := by
  classical
  have hface := isFace_unitFace (z := z) hPA hAξ
  have hmem : ∀ q ∈ polytopeMonoid L.toDiscreteSubfieldOver t, monomialTerm e q ∈ ξ := fun q hq => hAξ (hPA (monomialTerm_mem_logChartAlgebra (z := z) hq))
  choose qQ hqQF hqQlam using hlamS
  let χ : (Fin r' → ℤ) → K'ˣ := fun b => if hb : b ∈ Q then
      Units.mk0 (ρ ⟨monomialTerm e (qQ b hb), hmem _ (hqQF b hb).1.1⟩) ((ne_zero_iff_isUnitIn hρ _).2 (hqQF b hb).2) else 1
  have hχ : ∀ b (hb : b ∈ Q), ((χ b : K'ˣ) : K') = ρ ⟨monomialTerm e (qQ b hb), hmem _ (hqQF b hb).1.1⟩ := by
    intro b hb
    simp only [χ, dif_pos hb, Units.val_mk0]
  let C : Subgroup K'ˣ := (Units.map (algebraMap kk K').toMonoidHom).range
  have hmult : ∀ b ∈ Q, ∀ b' ∈ Q, ∃ c ∈ C, χ (b + b') = c * χ b * χ b' := by
    intro b hb b' hb'
    have hbb := Q.add_mem hb hb'
    have hq1 := hqQF b hb
    have hq2 := hqQF b' hb'
    have hq3 := hqQF (b + b') hbb
    have hp : ((qQ b hb).1 * (qQ b' hb').1, (qQ b hb).2 + (qQ b' hb').2) ∈ unitFace L t e ξ :=
      (hface.2.2 _ hq1.1 _ hq2.1).2 ⟨hq1, hq2⟩
    have h32 : (qQ (b + b') hbb).2 = ((qQ b hb).1 * (qQ b' hb').1, (qQ b hb).2 + (qQ b' hb').2).2 := by
      refine hlamI _ hq3 _ hp ?_
      rw [hqQlam]
      show b + b' = lam ((qQ b hb).2 + (qQ b' hb').2)
      rw [hlamA _ hq1 _ hq2, hqQlam, hqQlam]
    obtain ⟨κ, hκ, hr⟩ := exists_residue_eq_mul_of_exponent_eq hv hρ hq3.2 hp.2 h32 ⟨_, hmem _ hq3.1.1⟩ ⟨_, hmem _ hp.1.1⟩ rfl rfl
    refine ⟨Units.map (algebraMap kk K').toMonoidHom (Units.mk0 κ hκ), ⟨_, rfl⟩, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, hχ _ hbb, hχ _ hb, hχ _ hb', hr, mul_assoc, ← map_mul]
    congr 2
    exact Subtype.ext (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul e _ _)
  obtain ⟨eb, heb⟩ := hCh K'ˣ C r' Q χ hQcl hmult
  refine ⟨eb, fun q hq x hx => ?_⟩
  have hb := hlamQ q hq
  obtain ⟨c, ⟨u, rfl⟩, hc⟩ := heb _ hb
  have h0 : (qQ _ hb).2 = q.2 := hlamI _ (hqQF _ hb) _ hq (hqQlam _ hb)
  obtain ⟨κ, hκ, hr⟩ := exists_residue_eq_mul_of_exponent_eq hv hρ hq.2 (hqQF _ hb).2 h0.symm x ⟨_, hmem _ (hqQF _ hb).1.1⟩ hx rfl
  refine ⟨κ * (u : kk), mul_ne_zero hκ u.ne_zero, ?_⟩
  rw [hr, ← hχ _ hb, hc, Units.val_mul, map_mul, mul_assoc]
  rfl

theorem monomialResidue_of_lattice_character_kernel_induction (g : RankOneBase kk) (hLat : ExistsSaturatedLatticeOfFace.{u}) (hCh : ExistsCharacterOfQuasiMultiplicative.{u}) (hK : NonUnitMemFacePrime.{u}) (hI : ResidueTermsLinearIndependent.{u}) : ResidueChartIsEtaleLogChart g := by
  intro K _ _ L A' r s m t e z hch ξ hξ hMM K' _ _ ρ hρ
  classical
  obtain ⟨hchA, hm, ⟨hPA, hEt⟩, hli⟩ := id hch
  have hloc := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hξ).2
  have hAξ : A' ≤ ξ := hloc.1
  have hPξ : logChartAlgebra L t e z ≤ ξ := hPA.trans hAξ
  have hv : IsInClosedFiber L ξ := hMM.1
  have hface := isFace_unitFace (z := z) hPA hAξ
  have hker := hK kk g K L A' r s m t e z hch ξ hξ hMM.2
  obtain ⟨r', lam, Q, hQfg, hQsat, hQcl, hlamQ, hlamS, hlamA, hlamI⟩ := hLat kk g g.E₀ L.toDiscreteSubfieldOver r m t hm _ hface
  obtain ⟨eb, heb⟩ := exists_torusPoint_residue_eq_const_mul_monomial hCh hPA hAξ hv hρ lam Q hQcl hlamS hlamA hlamI hlamQ
  have hmem : ∀ q ∈ polytopeMonoid L.toDiscreteSubfieldOver t, monomialTerm e q ∈ ξ := fun q hq => hPξ (monomialTerm_mem_logChartAlgebra hq)
  let W : Fin s → K' := fun i => ρ ⟨z i, hPξ (coordinate_mem_logChartAlgebra i)⟩
  have hMonomialResidue : ∀ a ∈ Q, ∃ q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t, ∀ x : ξ, (x : L.FormField) = monomialTerm e q → ρ x = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a := by
    intro a ha
    obtain ⟨q, hqF, hqa⟩ := hlamS a ha
    obtain ⟨κ, hκ, hr⟩ := heb q hqF ⟨_, hmem q hqF.1.1⟩ rfl
    obtain ⟨u, hu⟩ := exists_residueMap_levelIntegerToInteger_eq L.toDiscreteSubfieldOver κ⁻¹
    have hu0 : (u : L.E) ≠ 0 := by
      intro h
      have : u = 0 := Subtype.ext h
      rw [this, map_zero, map_zero] at hu
      exact inv_ne_zero hκ hu.symm
    have hu1 : (((u : L.E), (0 : Fin r → ℤ)) : L.E × (Fin r → ℤ)) ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t := by
      refine ⟨fun s' => ?_, hu0⟩
      show g.vE _ ≤ 1
      have hu2 : g.vE ((u : L.E) : g.Eb) ≤ 1 := u.2
      simpa using hu2
    refine ⟨_, mul_mem_unitMonomials hu1 hqF.1, fun x hx => ?_⟩
    have hx' : x = algebraMap L.valuation.integer ξ u * ⟨monomialTerm e q, hmem q hqF.1.1⟩ := by
      refine Subtype.ext ?_
      rw [hx, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const]
      rfl
    rw [hx', map_mul, hρ.compat, hu, hr, hqa, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ, map_one, one_mul]
  set Pb := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := kk) eb Q (Fin.elim0 : Fin 0 → K') W with hPb
  set Ab := imageSubalgebra ρ A' with hAb
  have hPA' : Pb ≤ Ab := by
    refine Algebra.adjoin_le ?_
    rintro y ((⟨a, ha, rfl⟩ | ⟨i, -⟩) | ⟨i, rfl⟩)
    · obtain ⟨q, hq, hx⟩ := hMonomialResidue a ha
      exact (mem_imageSubalgebra_iff hρ).2 ⟨⟨monomialTerm e q, hmem q hq.1⟩, hPA (monomialTerm_mem_logChartAlgebra hq.1), hx _ rfl⟩
    · exact Fin.elim0 i
    · exact (mem_imageSubalgebra_iff hρ).2 ⟨_, hPA (coordinate_mem_logChartAlgebra i), rfl⟩
  have hImageMemPb : ∀ x (hx : x ∈ logChartAlgebra L t e z) (h : x ∈ ξ), ρ ⟨x, h⟩ ∈ Pb := by
    intro x hx
    have hx' : x ∈ Algebra.adjoin L.valuation.integer (({f | ∃ q ∈ polytopeMonoid L.toDiscreteSubfieldOver t, f = monomialTerm e q} ∪ Set.range z) ∪
        Set.range (Fin.elim0 : Fin 0 → L.FormField)) := hx
    clear hx
    induction hx' using Algebra.adjoin_induction with
    | mem x hx =>
      intro h
      rcases hx with (⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, -⟩
      · by_cases hq0 : q.1 = 0
        · rw [show (⟨monomialTerm e q, h⟩ : ξ) = 0 from Subtype.ext (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_eq_zero e hq0), map_zero]
          exact Pb.zero_mem
        by_cases hqU : IsUnitIn ξ (monomialTerm e q)
        · have hqF : q ∈ unitFace L t e ξ := ⟨⟨hq, hq0⟩, hqU⟩
          obtain ⟨κ, -, hr⟩ := heb q hqF ⟨_, h⟩ rfl
          rw [hr]
          exact Pb.mul_mem (Pb.algebraMap_mem κ) (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hlamQ q hqF, rfl⟩)))
        · rw [(hρ.ker _).2 ⟨h, hqU⟩]
          exact Pb.zero_mem
      · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
      · exact Fin.elim0 i
    | algebraMap c =>
      intro h
      rw [show (⟨algebraMap L.valuation.integer L.FormField c, h⟩ : ξ) = algebraMap L.valuation.integer ξ c from rfl, hρ.compat]
      exact Pb.algebraMap_mem _
    | add x y hx hy ihx ihy =>
      intro h
      rw [show (⟨x + y, h⟩ : ξ) = ⟨x, hPξ hx⟩ + ⟨y, hPξ hy⟩ from rfl, RingHom.map_add]
      exact Pb.add_mem (ihx _) (ihy _)
    | mul x y hx hy ihx ihy =>
      intro h
      rw [show (⟨x * y, h⟩ : ξ) = ⟨x, hPξ hx⟩ * ⟨y, hPξ hy⟩ from rfl, map_mul]
      exact Pb.mul_mem (ihx _) (ihy _)
  have hPbLeImageSubalgebra : Pb ≤ imageSubalgebra ρ (logChartAlgebra L t e z) := by
    refine Algebra.adjoin_le ?_
    rintro y ((⟨a, ha, rfl⟩ | ⟨i, -⟩) | ⟨i, rfl⟩)
    · obtain ⟨q, hq, hx⟩ := hMonomialResidue a ha
      exact (mem_imageSubalgebra_iff hρ).2 ⟨⟨monomialTerm e q, hmem q hq.1⟩, monomialTerm_mem_logChartAlgebra hq.1, hx _ rfl⟩
    · exact Fin.elim0 i
    · exact (mem_imageSubalgebra_iff hρ).2 ⟨_, coordinate_mem_logChartAlgebra i, rfl⟩
  let ρP : logChartAlgebra L t e z →+* Pb := (ρ.comp (Subalgebra.inclusion hPξ).toRingHom).codRestrict Pb fun x => hImageMemPb x.1 x.2 _
  let ρA : A' →+* Ab := (ρ.comp (Subalgebra.inclusion hAξ).toRingHom).codRestrict Ab fun x => (mem_imageSubalgebra_iff hρ).2 ⟨_, x.2, rfl⟩
  have hsurjP : Function.Surjective ρP := by
    rintro ⟨y, hy⟩
    obtain ⟨f, hf, rfl⟩ := (mem_imageSubalgebra_iff hρ).1 (hPbLeImageSubalgebra hy)
    exact ⟨⟨f, hf⟩, rfl⟩
  have hsurjA : Function.Surjective ρA := by
    rintro ⟨y, hy⟩
    obtain ⟨f, hf, rfl⟩ := (mem_imageSubalgebra_iff hρ).1 hy
    exact ⟨⟨f, hf⟩, rfl⟩
  have hkerP : RingHom.ker ρP = faceComplementIdeal L t e z (unitFace L t e ξ) := by
    apply le_antisymm
    · intro x hx
      have h0 : ρ ⟨x, hPξ x.2⟩ = 0 := congrArg Subtype.val (RingHom.mem_ker.1 hx)
      exact hker x ((hρ.ker _).1 h0)
    · refine Ideal.span_le.2 ?_
      rintro x ⟨q, ⟨hq, hqF⟩, hx⟩
      refine RingHom.mem_ker.2 (Subtype.ext ?_)
      show ρ ⟨x, hPξ x.2⟩ = 0
      refine (hρ.ker _).2 ⟨hPξ x.2, fun hU => hqF ⟨hq, ?_⟩⟩
      rwa [← hx]
  haveI : IsIntegrallyClosed (logChartAlgebra L t e z ⧸ faceComplementIdeal L t e z (unitFace L t e ξ)) :=
    (faceQuotientIsNormalDomain kk g g.E₀ K L r s m t e z hm hli _ hface).2
  haveI hPbN : IsIntegrallyClosed Pb :=
    IsIntegrallyClosed.of_equiv ((Ideal.quotEquivOfEq hkerP.symm).trans (RingHom.quotientKerEquivOfSurjective hsurjP))
  letI iPA : Algebra Pb Ab := (Subalgebra.inclusion hPA').toRingHom.toAlgebra
  letI iPPA : Algebra (logChartAlgebra L t e z) A' := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  haveI : Algebra.Etale (logChartAlgebra L t e z) A' := hEt
  letI iPPb : Algebra (logChartAlgebra L t e z) Pb := ρP.toAlgebra
  letI iPAb : Algebra (logChartAlgebra L t e z) Ab := (ρA.comp (Subalgebra.inclusion hPA).toRingHom).toAlgebra
  haveI : IsScalarTower (logChartAlgebra L t e z) Pb Ab := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let fA : A' →ₐ[logChartAlgebra L t e z] Ab := { ρA with commutes' := fun _ => rfl }
  haveI : Algebra.FormallyUnramified (logChartAlgebra L t e z) Ab := Algebra.FormallyUnramified.of_surjective fA hsurjA
  haveI : Algebra.FormallyUnramified Pb Ab := Algebra.FormallyUnramified.of_restrictScalars (logChartAlgebra L t e z) Pb Ab
  have hAfg : Ab.FG := imageSubalgebra_fg hρ hAξ hchA.1
  haveI : Algebra.FiniteType kk Ab := (Subalgebra.fg_iff_finiteType _).1 hAfg
  haveI : IsScalarTower kk Pb Ab := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType Pb Ab := Algebra.FiniteType.of_restrictScalars_finiteType kk Pb Ab
  haveI hEtb : Algebra.Etale Pb Ab := etale_of_formallyUnramified_of_injective Pb Ab (Subalgebra.inclusion_injective hPA')
  haveI : IsScalarTower Pb Ab K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hchart : Desingularization.LogRegularModels.IsAffineChart Ab := by
    refine ⟨hAfg, fun x => exists_eq_div_of_mem_imageSubalgebra hρ hloc x, fun x hx => ?_⟩
    have hgen : ∀ x : K', ∃ a b : Ab, algebraMap Ab K' b ≠ 0 ∧ x = algebraMap Ab K' a / algebraMap Ab K' b := by
      intro x
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_eq_div_of_mem_imageSubalgebra hρ hloc x
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, rfl⟩
    obtain ⟨b, hb⟩ := Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.exists_eq_algebraMap_of_isIntegral_of_etale (P := Pb) (B := Ab) (K := K') Subtype.val_injective hgen x hx
    rw [hb]; exact b.2
  choose qQ hqQF hqQlam using hlamS
  let ι := Q × ((Fin 0 ⊕ Fin s) →₀ ℕ)
  let β : ι → (Fin s ⊕ Fin 0) →₀ ℕ := fun i => Finsupp.equivCongrLeft (Equiv.sumComm (Fin 0) (Fin s)) i.2
  have hzs : ∀ j, Sum.elim z (Fin.elim0 : Fin 0 → L.FormField) j ∈ ξ := by
    rintro (j | j)
    · exact hPξ (coordinate_mem_logChartAlgebra j)
    · exact Fin.elim0 j
  let zξ : Fin s ⊕ Fin 0 → ξ := fun j => ⟨_, hzs j⟩
  let fξ : ι → ξ := fun i => ⟨monomialTerm e (qQ i.1 i.1.2), hmem _ (hqQF _ _).1.1⟩ * (β i).prod fun j n => zξ j ^ n
  have hfξ : ∀ i, (fξ i : L.FormField) = monomialTerm e (qQ i.1 i.1.2) * (β i).prod fun j n => Sum.elim z (Fin.elim0 : Fin 0 → L.FormField) j ^ n := by
    intro i
    show ((⟨monomialTerm e (qQ i.1 i.1.2), _⟩ : ξ) : L.FormField) * (ξ.val ((β i).prod fun j n => zξ j ^ n)) = _
    rw [map_finsuppProd]
    simp only [map_pow]
    rfl
  have hinj : Function.Injective fun i : ι => ((qQ i.1 i.1.2).2, β i) := by
    rintro ⟨⟨a, ha⟩, b⟩ ⟨⟨a', ha'⟩, b'⟩ h
    simp only [Prod.mk.injEq] at h
    have h1 : a = a' := by
      rw [← hqQlam a ha, ← hqQlam a' ha', h.1]
    subst h1
    exact Prod.ext rfl ((Finsupp.equivCongrLeft _).injective h.2)
  have hind := hI kk g K L A' r s m t e z hch ξ hξ hv hker K' ρ hρ ι (fun i => qQ i.1 i.1.2) β fξ (fun i => hqQF _ _) hinj hfξ
  choose κ hκ hκr using fun i : ι => heb (qQ i.1 i.1.2) (hqQF _ _) ⟨_, hmem _ (hqQF _ _).1.1⟩ rfl
  have hLI : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialsLinearIndependent (k := kk) eb Q (Fin.elim0 : Fin 0 → K') W := by
    have := hind.units_smul (fun i => (Units.mk0 (κ i) (hκ i))⁻¹)
    unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialsLinearIndependent
    convert this using 1
    funext i
    simp only [Pi.smul_apply']
    rw [Units.smul_def, Algebra.smul_def]
    show _ = algebraMap kk K' ((Units.mk0 (κ i) (hκ i))⁻¹ : kkˣ) * ρ (⟨monomialTerm e (qQ i.1 i.1.2), _⟩ * (β i).prod fun j n => zξ j ^ n)
    rw [map_mul, hκr i, map_finsuppProd, hqQlam, Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_assoc, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (hκ i), map_one, one_mul]
    congr 1
    simp only [β, Finsupp.equivCongrLeft_apply, Finsupp.prod_equivMapDomain]
    refine Finsupp.prod_congr fun j _ => ?_
    rcases j with j | j
    · exact Fin.elim0 j
    · simp only [map_pow]
      rfl
  obtain ⟨S, hS, -⟩ := hQfg.exists_minimal_closure_eq
  have hSQ : ∀ x ∈ S, x ∈ Q := fun x hx => hS ▸ AddSubmonoid.subset_closure hx
  have ha₀ : (∑ x ∈ S, x) ∈ Q := Q.sum_mem hSQ
  have hord : ∀ a ∈ Q, ∃ n : ℕ, n • (∑ x ∈ S, x) - a ∈ Q := by
    intro a ha
    rw [← hS] at ha
    induction ha using AddSubmonoid.closure_induction with
    | mem x hx =>
      refine ⟨1, ?_⟩
      rw [one_smul, ← Finset.add_sum_erase S _ hx, add_sub_cancel_left]
      exact Q.sum_mem fun y hy => hSQ y (Finset.mem_of_mem_erase hy)
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨n', hn'⟩ := hy
      refine ⟨n + n', ?_⟩
      have : (n + n') • (∑ x ∈ S, x) - (x + y) = (n • (∑ x ∈ S, x) - x) + (n' • (∑ x ∈ S, x) - y) := by rw [add_smul]; abel
      rw [this]; exact Q.add_mem hn hn'
  refine ⟨r', eb, Q, W, ∑ x ∈ S, x, ⟨hchart, (AddSubmonoid.fg_iff Q).2 ⟨_, hS, S.finite_toSet⟩, hQsat, hQcl, ⟨hPA', hEtb⟩, hLI, ha₀, hord, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨q, hq, hx⟩ := hMonomialResidue a ha
    exact ⟨⟨monomialTerm e q, hmem q hq.1⟩, monomialTerm_mem_monomialsAtPoint hPA hq, hx _ rfl⟩
  · intro q hq x hx
    exact ⟨lam q.2, hlamQ q hq, heb q hq x hx⟩

end Desingularization.SemistableReduction.LevelIdeals.MonomialResidues
