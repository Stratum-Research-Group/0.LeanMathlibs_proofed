import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FormallyUnramifiedQuotient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.FieldSubalgebraReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ResidueMapRestriction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtalenessOverLogCoordinates
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.EtaleLogChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ξ B : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

theorem isUnitIn_of_residue_ne_zero (hρ : IsResidueMap ξ ρ) {f : ξ} (h : ρ f ≠ 0) : IsUnitIn ξ (f : K) := by
  by_contra hc
  exact h ((hρ.2 f).2 hc)

theorem containsConstants_of_isResidueMap (hρ : IsResidueMap ξ ρ) : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ContainsConstants ξ := by
  intro c
  by_cases hc : vk c ≤ 1
  · exact ξ.algebraMap_mem (⟨c, hc⟩ : vk.integer)
  · have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hci : vk c⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (not_le.1 hc).le
    have h1 : ρ (algebraMap vk.integer ξ ⟨c⁻¹, hci⟩) ≠ 0 := by
      rw [ρ.commutes]
      show algebraMap k K' c⁻¹ ≠ 0
      simpa using hc0
    have h2 := (isUnitIn_of_residue_ne_zero hρ h1).2.2
    have h3 : ((algebraMap vk.integer ξ ⟨c⁻¹, hci⟩ : ξ) : K) = algebraMap k K c⁻¹ := rfl
    rw [h3, map_inv₀, inv_inv] at h2
    exact h2

section
variable {r : ℕ} {e : Fin r → Kˣ} {eb : Fin r → K'ˣ}

theorem residue_laurentMonomial (hρ : IsResidueMap ξ ρ) (he : ∀ i, ∃ h : (e i : K) ∈ ξ, ρ ⟨e i, h⟩ = eb i) (a : Fin r → ℤ) :
    ∃ h : laurentMonomial e a ∈ ξ, ρ ⟨laurentMonomial e a, h⟩ = laurentMonomial eb a := by
  have hu : ∀ i, IsUnitIn ξ (e i : K) := fun i => by
    obtain ⟨h, h1⟩ := he i
    exact isUnitIn_of_residue_ne_zero hρ (f := ⟨e i, h⟩) (by rw [h1]; exact (eb i).ne_zero)
  let u : Fin r → ξˣ := fun i => ⟨⟨e i, (hu i).1⟩, ⟨(e i : K)⁻¹, (hu i).2.2⟩, Subtype.ext (mul_inv_cancel₀ (e i).ne_zero),
    Subtype.ext (inv_mul_cancel₀ (e i).ne_zero)⟩
  let U : ξˣ →* Kˣ := Units.map (ξ.val : ξ →* K)
  let V : ξˣ →* K'ˣ := Units.map (ρ : ξ →* K')
  have hU : ∀ i, U (u i) = e i := fun i => Units.ext rfl
  have hV : ∀ i, V (u i) = eb i := fun i => Units.ext (he i).2
  have h1 : (∏ i, e i ^ a i : Kˣ) = U (∏ i, u i ^ a i) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_zpow, hU]
  have h2 : (∏ i, eb i ^ a i : K'ˣ) = V (∏ i, u i ^ a i) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_zpow, hV]
  have h3 : laurentMonomial e a = (((∏ i, u i ^ a i : ξˣ) : ξ) : K) := by
    unfold laurentMonomial
    rw [h1]
    rfl
  refine ⟨h3 ▸ Subtype.mem _, ?_⟩
  have h4 : (⟨laurentMonomial e a, h3 ▸ Subtype.mem _⟩ : ξ) = ((∏ i, u i ^ a i : ξˣ) : ξ) := Subtype.ext h3
  rw [h4]
  unfold laurentMonomial
  rw [h2]
  rfl

theorem residue_monomialTerm (hρ : IsResidueMap ξ ρ) (he : ∀ i, ∃ h : (e i : K) ∈ ξ, ρ ⟨e i, h⟩ = eb i) (q : k × (Fin r → ℤ)) :
    ∃ h : monomialTerm e q ∈ ξ, ρ ⟨monomialTerm e q, h⟩ = monomialTerm eb q := by
  obtain ⟨h1, h2⟩ := residue_laurentMonomial hρ he q.2
  have hk := containsConstants_of_isResidueMap hρ q.1
  refine ⟨ξ.mul_mem hk h1, ?_⟩
  have : (⟨monomialTerm e q, ξ.mul_mem hk h1⟩ : ξ) = ⟨algebraMap k K q.1, hk⟩ * ⟨laurentMonomial e q.2, h1⟩ := rfl
  rw [this, map_mul, h2, Desingularization.SemistableReduction.LevelSubrings.FieldSubalgebra.residueMap_algebraMap (containsConstants_of_isResidueMap hρ) ρ q.1]
  rfl
end

section
variable {r s c : ℕ} {Q : Set (k × (Fin r → ℤ))} {e : Fin r → Kˣ} {eb : Fin r → K'ˣ} {z : Fin s → K} {zb : Fin s → K'} {y : Fin c → K}

theorem residue_mem_monoidTermAlgebra (hρ : IsResidueMap ξ ρ) (he : ∀ i, ∃ h : (e i : K) ∈ ξ, ρ ⟨e i, h⟩ = eb i) (hz : ∀ i, ∃ h : z i ∈ ξ, ρ ⟨z i, h⟩ = zb i)
    (hy : ∀ l, y l ∈ nonunitsIn ξ) : ∀ x ∈ monoidTermAlgebra (vk := vk) e Q (Fin.append z y) (Fin.elim0 : Fin 0 → K),
      ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ monoidTermAlgebra (vk := vk) eb Q zb (Fin.elim0 : Fin 0 → K') := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, -⟩
    · obtain ⟨h, h1⟩ := residue_monomialTerm hρ he q
      exact ⟨h, h1 ▸ Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))⟩
    · refine Fin.addCases (fun i => ?_) (fun l => ?_) i
      · rw [Fin.append_left]
        obtain ⟨h, h1⟩ := hz i
        exact ⟨h, h1 ▸ Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩
      · rw [Fin.append_right]
        refine ⟨(hy l).1, ?_⟩
        rw [(hρ.2 ⟨y l, (hy l).1⟩).2 (hy l).2]
        exact Subalgebra.zero_mem _
    · exact i.elim0
  | algebraMap a => exact ⟨ξ.algebraMap_mem a, by
      have : (⟨algebraMap vk.integer K a, ξ.algebraMap_mem a⟩ : ξ) = algebraMap vk.integer ξ a := rfl
      rw [this, ρ.commutes]
      exact Subalgebra.algebraMap_mem _ a⟩
  | add a b _ _ ha hb =>
    obtain ⟨h1, h2⟩ := ha
    obtain ⟨h3, h4⟩ := hb
    exact ⟨ξ.add_mem h1 h3, by
      have : (⟨a + b, ξ.add_mem h1 h3⟩ : ξ) = ⟨a, h1⟩ + ⟨b, h3⟩ := rfl
      rw [this, map_add]
      exact Subalgebra.add_mem _ h2 h4⟩
  | mul a b _ _ ha hb =>
    obtain ⟨h1, h2⟩ := ha
    obtain ⟨h3, h4⟩ := hb
    exact ⟨ξ.mul_mem h1 h3, by
      have : (⟨a * b, ξ.mul_mem h1 h3⟩ : ξ) = ⟨a, h1⟩ * ⟨b, h3⟩ := rfl
      rw [this, map_mul]
      exact Subalgebra.mul_mem _ h2 h4⟩

theorem residue_monoidTermAlgebra_surjective (hρ : IsResidueMap ξ ρ) (he : ∀ i, ∃ h : (e i : K) ∈ ξ, ρ ⟨e i, h⟩ = eb i) (hz : ∀ i, ∃ h : z i ∈ ξ, ρ ⟨z i, h⟩ = zb i) :
    ∀ w ∈ monoidTermAlgebra (vk := vk) eb Q zb (Fin.elim0 : Fin 0 → K'), ∃ x ∈ monoidTermAlgebra (vk := vk) e Q (Fin.append z y) (Fin.elim0 : Fin 0 → K),
      ∃ h : x ∈ ξ, ρ ⟨x, h⟩ = w := by
  intro w hw
  induction hw using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with (⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, -⟩
    · obtain ⟨h, h1⟩ := residue_monomialTerm hρ he q
      exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)), h, h1⟩
    · obtain ⟨h, h1⟩ := hz i
      exact ⟨z i, Algebra.subset_adjoin (Or.inl (Or.inr ⟨Fin.castAdd c i, Fin.append_left z y i⟩)), h, h1⟩
    · exact i.elim0
  | algebraMap a => exact ⟨algebraMap vk.integer K a, Subalgebra.algebraMap_mem _ a, ξ.algebraMap_mem a, ρ.commutes a⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, h1, rfl⟩ := ha
    obtain ⟨x', hx', h3, rfl⟩ := hb
    exact ⟨x + x', Subalgebra.add_mem _ hx hx', ξ.add_mem h1 h3, map_add ρ ⟨x, h1⟩ ⟨x', h3⟩⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x, hx, h1, rfl⟩ := ha
    obtain ⟨x', hx', h3, rfl⟩ := hb
    exact ⟨x * x', Subalgebra.mul_mem _ hx hx', ξ.mul_mem h1 h3, map_mul ρ ⟨x, h1⟩ ⟨x', h3⟩⟩

theorem formallyUnramified_of_isEtaleInclusion_residue (hB : SpecLocalizationProperties vk) {A'' : Subalgebra vk.integer K'} (hBl : IsLocalSubalgebra B) (hBξ : B ≤ ξ) (hρ : IsResidueMap ξ ρ) (hT : residueImage ρ B ∈ spec A'')
    (hcl : closureIdeal ξ B = span B (Set.range y)) (he : ∀ i, ∃ h : (e i : K) ∈ ξ, ρ ⟨e i, h⟩ = eb i)
    (hz : ∀ i, ∃ h : z i ∈ ξ, ρ ⟨z i, h⟩ = zb i)
    (hPA : monoidTermAlgebra (vk := vk) eb Q zb (Fin.elim0 : Fin 0 → K') ≤ A'') (hEt : IsEtaleInclusion (monoidTermAlgebra (vk := vk) eb Q zb (Fin.elim0 : Fin 0 → K')) A'' hPA)
    (hEss : Algebra.EssFiniteType vk.integer B) (hPB : monoidTermAlgebra (vk := vk) e Q (Fin.append z y) (Fin.elim0 : Fin 0 → K) ≤ B) :
    @Algebra.FormallyUnramified (monoidTermAlgebra (vk := vk) e Q (Fin.append z y) (Fin.elim0 : Fin 0 → K)) B _ _ (Subalgebra.inclusion hPB).toRingHom.toAlgebra := by
  classical
  set P := monoidTermAlgebra (vk := vk) e Q (Fin.append z y) (Fin.elim0 : Fin 0 → K) with hP
  set Pb := monoidTermAlgebra (vk := vk) eb Q zb (Fin.elim0 : Fin 0 → K') with hPb
  set T := residueImage ρ B with hTdef
  have hyB : ∀ l, y l ∈ closureIdeal ξ B := fun l => by
    rw [hcl]
    exact Submodule.subset_span ⟨l, rfl⟩
  have hyN : ∀ l, y l ∈ nonunitsIn ξ := fun l => (hyB l).2 hBξ
  have hAT : A'' ≤ T := ((hB.spec_iff.1 hT).2).1
  let φ₀ : B →ₐ[vk.integer] T := (SemistableOfSemistableStratum.residueMapRestrict ρ hBξ).codRestrict T fun b => (SemistableOfSemistableStratum.mem_residueImage_iff hBξ).2 ⟨b, rfl⟩
  let _ : Algebra P B := (Subalgebra.inclusion hPB).toRingHom.toAlgebra
  let _ : Algebra P T := (φ₀.toRingHom.comp (algebraMap P B)).toAlgebra
  let φ : B →ₐ[P] T := { φ₀.toRingHom with commutes' := fun _ => rfl }
  have hφs : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    obtain ⟨b, hb⟩ := (SemistableOfSemistableStratum.mem_residueImage_iff hBξ).1 hw
    exact ⟨b, Subtype.ext hb⟩
  have : IsLocalRing B := hB.loc_iff.1 hBl
  have : IsScalarTower vk.integer P B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType P B := Algebra.EssFiniteType.of_comp vk.integer P B
  let ψ : P →+* Pb := (ρ.toRingHom.comp (Subalgebra.inclusion (hPB.trans hBξ)).toRingHom).codRestrict Pb.toSubring
    fun x => (residue_mem_monoidTermAlgebra hρ he hz hyN x.1 x.2).2
  have hψ : Function.Surjective ψ := by
    rintro ⟨w, hw⟩
    obtain ⟨x, hx, h, h1⟩ := residue_monoidTermAlgebra_surjective (y := y) hρ he hz w hw
    exact ⟨⟨x, hx⟩, Subtype.ext h1⟩
  have h1 : ψ.FormallyUnramified := RingHom.FormallyUnramified.of_surjective hψ
  have h2 : (Subalgebra.inclusion hPA).toRingHom.FormallyUnramified := by
    unfold RingHom.FormallyUnramified
    letI : Algebra Pb A'' := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
    haveI : Algebra.Etale Pb A'' := hEt
    infer_instance
  have h3 : (Subalgebra.inclusion hAT).toRingHom.FormallyUnramified := by
    obtain ⟨p, hpP, -, -, hIsLoc⟩ := hB.atPrime hAT hT
    unfold RingHom.FormallyUnramified
    letI : Algebra A'' T := (Subalgebra.inclusion hAT).toRingHom.toAlgebra
    haveI : IsLocalization.AtPrime T p := hIsLoc
    exact Algebra.FormallyUnramified.of_isLocalization p.primeCompl
  have h4 := (h1.comp h2).comp h3
  have h5 : algebraMap P T = (Subalgebra.inclusion hAT).toRingHom.comp ((Subalgebra.inclusion hPA).toRingHom.comp ψ) :=
    RingHom.ext fun x => Subtype.ext rfl
  have : Algebra.FormallyUnramified P T := by
    rw [← RingHom.formallyUnramified_algebraMap, h5]
    exact h4
  let J : Ideal P := Ideal.span (Set.range fun l => (⟨y l, Algebra.subset_adjoin (Or.inl (Or.inr ⟨Fin.natAdd s l, Fin.append_right z y l⟩))⟩ : P))
  have hker : RingHom.ker φ.toRingHom = J.map (algebraMap P B) := by
    have hyBs : Set.range y ⊆ (B : Set K) := by
      rintro _ ⟨l, rfl⟩
      exact (hyB l).1
    have hset : (algebraMap P B) '' (Set.range fun l => (⟨y l, Algebra.subset_adjoin (Or.inl (Or.inr ⟨Fin.natAdd s l, Fin.append_right z y l⟩))⟩ : P))
        = (Subtype.val : B → K) ⁻¹' Set.range y := by
      ext b
      constructor
      · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
        exact ⟨l, rfl⟩
      · rintro ⟨l, hl⟩
        exact ⟨_, ⟨l, rfl⟩, Subtype.ext hl⟩
    rw [Ideal.map_span, hset]
    ext b
    rw [← mem_span_iff hyBs b.2, ← hcl, RingHom.mem_ker]
    constructor
    · intro h0
      have h00 : ρ ⟨b, hBξ b.2⟩ = 0 := congrArg Subtype.val h0
      exact ⟨b.2, fun _ => ⟨hBξ b.2, (hρ.2 ⟨b, hBξ b.2⟩).1 h00⟩⟩
    · intro hb
      exact Subtype.ext ((hρ.2 ⟨b, hBξ b.2⟩).2 (hb.2 hBξ).2)
  exact formallyUnramified_of_surjective_of_ker_eq_map φ hφs J hker
end
end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.EtaleLogChart
