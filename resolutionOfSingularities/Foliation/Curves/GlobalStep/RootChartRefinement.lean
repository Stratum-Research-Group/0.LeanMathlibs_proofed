import Foliation.Curves.GlobalStep.RootChartExistence
import Foliation.Curves.GlobalStep.InvariantIdealsSumProduct
import Foliation.Curves.GlobalStep.DescentGeneratorsAndChartUnits

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep

universe u

theorem exists_derivation_extension_of_isAlgebraic {k K E : Type u} [Field k] [Field K] [CharZero K] [Algebra k K] [Field E] [Algebra K E] [Algebra k E]
    [IsScalarTower k K E] [Algebra.IsAlgebraic K E] (D : Derivation k K K) (c : E) :
    ∃ δ : Derivation k E E, ∀ a : K, δ (algebraMap K E a) = c * algebraMap K E (D a) := by
  let D₀ : Derivation k K E := ((LinearMap.mulLeft K c).comp (Algebra.linearMap K E)).compDer D
  obtain ⟨δ, hδ⟩ := Algebra.exists_derivation_extend_algebraic (R := k) (F := K) (F' := E) (M := E) D₀
  refine ⟨δ, fun a => ?_⟩
  have := congrArg (fun d : Derivation k K E => d a) hδ
  simp only [Derivation.compAlgebraMap_apply] at this
  rw [this]; rfl

theorem derivation_compat_of_isAlgebraic {k K L' F : Type u} [Field k] [Field K] [CharZero K] [Algebra k K] [Field L'] [Algebra K L']
    [Algebra k L'] [IsScalarTower k K L'] [Algebra.IsAlgebraic K L'] [Field F] [Algebra K F] [Algebra k F]
    [IsScalarTower k K F] (δ : Derivation k F F) (δ' : Derivation k L' L') (ι : L' →ₐ[K] F) (u : F)
    (h : ∀ a : K, δ (algebraMap K F a) = u * ι (δ' (algebraMap K L' a))) : ∀ x, δ (ι x) = u * ι (δ' x) := by
  let _ : Algebra L' F := ι.toRingHom.toAlgebra
  have : IsScalarTower K L' F := IsScalarTower.of_algebraMap_eq (fun a => (ι.commutes a).symm)
  have : IsScalarTower k L' F := IsScalarTower.of_algebraMap_eq (fun a => by
    show algebraMap k F a = ι (algebraMap k L' a)
    rw [IsScalarTower.algebraMap_apply k K L', ι.commutes, ← IsScalarTower.algebraMap_apply])
  let D₁ : Derivation k L' F := δ.compAlgebraMap L'
  let D₂ : Derivation k L' F := ((LinearMap.mulLeft L' u).comp (Algebra.linearMap L' F)).compDer δ'
  have hD : D₁ = D₂ := by
    apply Algebra.derivation_eq_of_compAlgebraMap_eq (F := K)
    ext a
    show δ (ι (algebraMap K L' a)) = u * ι (δ' (algebraMap K L' a))
    rw [ι.commutes]; exact h a
  intro x
  exact congrArg (fun d : Derivation k L' F => d x) hD

section Build
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {Ω : Type u} [Field Ω] [Algebra K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω]

theorem finiteDimensional_adjoin_roots {m r : ℕ} (hm : 0 < m) {G : K} {T : Fin r → K} {g : Ω} {t : Fin r → Ω}
    (hg : g ^ m = algebraMap K Ω G) (ht : ∀ i, t i ^ m = algebraMap K Ω (T i)) :
    FiniteDimensional K (IntermediateField.adjoin K (insert g (Set.range t))) := by
  have hSint : ∀ x ∈ insert g (Set.range t), IsIntegral K x := by
    rintro x (rfl | ⟨i, rfl⟩)
    · exact IsIntegral.of_pow hm (by rw [hg]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow hm (by rw [ht i]; exact isIntegral_algebraMap)
  have : Finite ((insert g (Set.range t) : Set Ω)) := ((Set.finite_range t).insert g).to_subtype
  exact IntermediateField.finiteDimensional_adjoin hSint

theorem adjoin_roots_preimage_eq_top {r : ℕ} (g : Ω) (t : Fin r → Ω) :
    IntermediateField.adjoin K (insert (⟨g, IntermediateField.subset_adjoin K _ (Set.mem_insert g _)⟩ :
      IntermediateField.adjoin K (insert g (Set.range t)))
      (Set.range fun i => (⟨t i, IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem g ⟨i, rfl⟩)⟩ :
        IntermediateField.adjoin K (insert g (Set.range t))))) = ⊤ := by
  have e : insert (⟨g, IntermediateField.subset_adjoin K _ (Set.mem_insert g _)⟩ :
      IntermediateField.adjoin K (insert g (Set.range t)))
      (Set.range fun i => (⟨t i, IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem g ⟨i, rfl⟩)⟩ :
        IntermediateField.adjoin K (insert g (Set.range t)))) =
      (Subtype.val : IntermediateField.adjoin K (insert g (Set.range t)) → Ω) ⁻¹' (insert g (Set.range t)) := by
    ext x; constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Set.mem_insert g _
      · exact Set.mem_insert_of_mem g ⟨i, rfl⟩
    · rintro (h | ⟨i, h⟩)
      · left; exact Subtype.ext h
      · right; exact ⟨i, Subtype.ext h⟩
  rw [e]; exact adjoin_preimage_eq_top _

noncomputable def rootChartOfRoots {D : Derivation k K K} {X W V : Model k K}
    (A : Subalgebra k K) (hA : IsAffineChart A) (hAV : spec A ⊆ V) (l : K)
    (hl : ∀ R ∈ spec A, ∀ R₀ ∈ X, Dominates R R₀ → IsLocalGeneratorAt k D R₀ l) (m : ℕ) (hm : 0 < m) (G : K)
    (hG : ∀ R ∈ spec A, IsDeltaLocalEquation D X W m R G) (r : ℕ) (T : Fin r → K) (hT0 : ∀ i, T i ≠ 0)
    (hTE : ∀ E, IsPrimeDivisorPoint W E → E ∈ spec A → E ∉ preimageNonGoodLocus D X W → ∀ i, T i ∈ E ∧ (T i)⁻¹ ∈ E)
    (g : Ω) (t : Fin r → Ω) (hg : g ^ m = algebraMap K Ω G) (ht : ∀ i, t i ^ m = algebraMap K Ω (T i)) :
    KummerChart D X W V (IntermediateField.adjoin K (insert g (Set.range t))) :=
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI := finiteDimensional_adjoin_roots hm hg ht
  haveI : Algebra.IsAlgebraic K (IntermediateField.adjoin K (insert g (Set.range t))) :=
    Algebra.IsAlgebraic.of_finite _ _
  { A := A, isChart := hA, spec_subset := hAV, l := l, isGeneratorAt := hl, m := m, m_pos := hm, G := G, isDeltaLocalEquation := hG, r := r, T := T,
    T_ne_zero := hT0, T_isUnit_off_nonGoodLocus := hTE,
    g := ⟨g, IntermediateField.subset_adjoin K _ (Set.mem_insert g _)⟩,
    t := fun i => ⟨t i, IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem g ⟨i, rfl⟩)⟩,
    g_pow := Subtype.ext (by simpa using hg),
    t_pow := fun i => Subtype.ext (by simpa using ht i),
    adjoin_eq_top := adjoin_roots_preimage_eq_top g t,
    δ := Classical.choose (exists_derivation_extension_of_isAlgebraic D ((⟨g, IntermediateField.subset_adjoin K _ (Set.mem_insert g _)⟩ :
      IntermediateField.adjoin K (insert g (Set.range t)))⁻¹ * algebraMap K _ l)),
    δ_eq := fun a => by
      rw [Classical.choose_spec (exists_derivation_extension_of_isAlgebraic D _) a, map_mul, mul_assoc],
    A' := integralClosureInExtension A _, A'_eq := coe_integralClosureInExtension A _ }

end Build

theorem chartsHaveCommonRefinement : ChartsHaveCommonRefinement.{u} := by
  intro k K _ _ _ _ D X W V hX hW hV R hR L₁ _ _ _ _ ch₁ L₂ _ _ _ _ ch₂ hR₁ hR₂
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hRW : R ∈ W := hV.1.1 hR

  obtain ⟨c, hcR, hc⟩ := isLocalGeneratorAt_ratio_mem hW hRW (ch₁.isGeneratorAt R hR₁) (ch₂.isGeneratorAt R hR₂)
  obtain ⟨c', hc'R, hc'⟩ := isLocalGeneratorAt_ratio_mem hW hRW (ch₂.isGeneratorAt R hR₂) (ch₁.isGeneratorAt R hR₁)
  obtain ⟨e, heU, he⟩ : ∃ e : K, IsUnitIn R e ∧ ch₁.l = e * ch₂.l := by
    by_cases hl : ch₁.l = 0
    · refine ⟨1, ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩, ?_⟩
      rw [hc', hl]; ring
    · have hcc' : c * c' = 1 := by
        have h1 : ch₁.l = (c * c') * ch₁.l := by rw [mul_assoc, ← hc', ← hc]
        have h2 : (c * c' - 1) * ch₁.l = 0 := by linear_combination -h1
        exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hl)
      refine ⟨c, ⟨hcR, left_ne_zero_of_mul_eq_one hcc', ?_⟩, hc⟩
      rw [← eq_inv_of_mul_eq_one_right hcc']; exact hc'R

  have hvU : IsUnitIn R (ch₂.G ^ ch₁.m / ch₁.G ^ ch₂.m) :=
    localEquationsDifferByUnit k K D X W hX hW R hRW ch₂.m ch₁.m ch₂.G ch₁.G ch₂.m_pos ch₁.m_pos (ch₂.isDeltaLocalEquation R hR₂) (ch₁.isDeltaLocalEquation R hR₁)
  set v : K := ch₂.G ^ ch₁.m / ch₁.G ^ ch₂.m with hv

  obtain ⟨f₁, hf₁A, f₂, hf₂A, hf₁U, hf₂U, heq⟩ := hb.refine ch₁.isChart ch₂.isChart hR₁ hR₂
  obtain ⟨hC, hspecC⟩ := hb.away_chart ch₁.isChart hf₁A hf₁U.2.1
  obtain ⟨-, hspecC₂⟩ := hb.away_chart ch₂.isChart hf₂A hf₂U.2.1
  have hRC : R ∈ spec (away ch₁.A f₁) := by rw [hspecC]; exact ⟨hR₁, hf₁U⟩
  obtain ⟨h, hhC, hhU, hTsub⟩ := hb.spread (T := {e, e⁻¹, v, v⁻¹}) hRC (Set.toFinite _) (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [heU.1, heU.2.2, hvU.1, hvU.2.2])
  obtain ⟨hA, hspecA⟩ := hb.away_chart hC hhC hhU.2.1
  set C := away ch₁.A f₁ with hCdef
  set A := away C h with hAdef
  have hAC : spec A ⊆ spec C := by rw [hspecA]; exact fun _ h' => h'.1
  have hA1 : spec A ⊆ spec ch₁.A := fun R' h' => by
    have := hAC h'; rw [hspecC] at this; exact this.1
  have hA2 : spec A ⊆ spec ch₂.A := fun R' h' => by
    have := hAC h'; rw [heq, hspecC₂] at this; exact this.1
  have hRA : R ∈ spec A := by rw [hspecA]; exact ⟨hRC, hhU⟩
  have hCA : C ≤ A := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hle1 : ch₁.A ≤ A := fun x hx => hCA (Algebra.subset_adjoin (Or.inl hx))
  have hle2 : ch₂.A ≤ A := fun x hx => hCA (by
    rw [heq]; exact (Algebra.subset_adjoin (Or.inl hx) : x ∈ away ch₂.A f₂))
  have heA : e ∈ A := hTsub (by simp)
  have heiA : e⁻¹ ∈ A := hTsub (by simp)
  have hvA : v ∈ A := hTsub (by simp)
  have hviA : v⁻¹ ∈ A := hTsub (by simp)

  let Ω := AlgebraicClosure K
  have : FiniteDimensional K L₁ := kummerChart_field_finiteDimensional ch₁
  have : Algebra.IsAlgebraic K L₁ := Algebra.IsAlgebraic.of_finite K L₁
  have : FiniteDimensional K L₂ := kummerChart_field_finiteDimensional ch₂
  have : Algebra.IsAlgebraic K L₂ := Algebra.IsAlgebraic.of_finite K L₂
  let φ₁ : L₁ →ₐ[K] Ω := IsAlgClosed.lift
  let φ₂ : L₂ →ₐ[K] Ω := IsAlgClosed.lift
  have hg₁0 : φ₁ ch₁.g ≠ 0 := (map_ne_zero φ₁).2 (kummerChart_equationRoot_ne_zero ch₁)
  set w : Ω := φ₂ ch₂.g / φ₁ ch₁.g with hw
  have hg : φ₁ ch₁.g ^ (ch₂.m * ch₁.m) = algebraMap K Ω (ch₁.G ^ ch₂.m) := by
    rw [mul_comm, pow_mul, ← map_pow, ch₁.g_pow, AlgHom.commutes, map_pow]
  have hg₂ : φ₂ ch₂.g ^ (ch₂.m * ch₁.m) = algebraMap K Ω (ch₂.G ^ ch₁.m) := by
    rw [pow_mul, ← map_pow, ch₂.g_pow, AlgHom.commutes, map_pow]
  have hwpow : w ^ (ch₂.m * ch₁.m) = algebraMap K Ω v := by
    rw [hw, div_pow, hg₂, hg, ← map_div₀]
  let tΩ : Fin (ch₁.r + ch₂.r + 1) → Ω :=
    Fin.append (Fin.append (fun i => φ₁ (ch₁.t i)) (fun j => φ₂ (ch₂.t j))) (fun _ : Fin 1 => w)
  let TN : Fin (ch₁.r + ch₂.r + 1) → K :=
    Fin.append (Fin.append (fun i => ch₁.T i ^ ch₂.m) (fun j => ch₂.T j ^ ch₁.m)) (fun _ : Fin 1 => v)
  have ht : ∀ i, tΩ i ^ (ch₂.m * ch₁.m) = algebraMap K Ω (TN i) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [tΩ, TN, Fin.append_left]
        rw [mul_comm, pow_mul, ← map_pow, ch₁.t_pow, AlgHom.commutes, map_pow]
      · simp only [tΩ, TN, Fin.append_left, Fin.append_right]
        rw [pow_mul, ← map_pow, ch₂.t_pow, AlgHom.commutes, map_pow]
    · simp only [tΩ, TN, Fin.append_right]; exact hwpow
  have hTN0 : ∀ i, TN i ≠ 0 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [TN, Fin.append_left]; exact pow_ne_zero _ (ch₁.T_ne_zero i)
      · simp only [TN, Fin.append_left, Fin.append_right]; exact pow_ne_zero _ (ch₂.T_ne_zero j)
    · simp only [TN, Fin.append_right]; exact hvU.2.1
  have hTNE : ∀ E, IsPrimeDivisorPoint W E → E ∈ spec A → E ∉ preimageNonGoodLocus D X W → ∀ i, TN i ∈ E ∧ (TN i)⁻¹ ∈ E := by
    intro E hE hEA hEZ i
    have hAE : A ≤ E := (hb.spec_iff.1 hEA).2.1
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [TN, Fin.append_left]
        obtain ⟨h1, h2⟩ := ch₁.T_isUnit_off_nonGoodLocus E hE (hA1 hEA) hEZ i
        exact ⟨E.pow_mem h1 _, by rw [← inv_pow]; exact E.pow_mem h2 _⟩
      · simp only [TN, Fin.append_left, Fin.append_right]
        obtain ⟨h1, h2⟩ := ch₂.T_isUnit_off_nonGoodLocus E hE (hA2 hEA) hEZ j
        exact ⟨E.pow_mem h1 _, by rw [← inv_pow]; exact E.pow_mem h2 _⟩
    · simp only [TN, Fin.append_right]; exact ⟨hAE hvA, hAE hviA⟩
  let EF : IntermediateField K Ω := IntermediateField.adjoin K (insert (φ₁ ch₁.g) (Set.range tΩ))
  let ch : KummerChart D X W V EF :=
    rootChartOfRoots A hA (hA1.trans ch₁.spec_subset) ch₁.l (fun R' h' => ch₁.isGeneratorAt R' (hA1 h')) (ch₂.m * ch₁.m)
      (Nat.mul_pos ch₂.m_pos ch₁.m_pos) (ch₁.G ^ ch₂.m) (fun R' h' => isDeltaLocalEquation_pow_index_mul ch₁.m_pos (ch₁.isDeltaLocalEquation R' (hA1 h')))
      _ TN hTN0 hTNE (φ₁ ch₁.g) tΩ hg ht
  have hmemE : ∀ y ∈ insert (φ₁ ch₁.g) (Set.range tΩ), y ∈ EF := fun y hy => IntermediateField.subset_adjoin K _ hy
  have hφE : ∀ {L' : Type u} [Field L'] [Algebra K L'] (φ : L' →ₐ[K] Ω) (S' : Set L'),
      IntermediateField.adjoin K S' = ⊤ → (∀ s ∈ S', φ s ∈ EF) → ∀ x, φ x ∈ EF := by
    intro L' _ _ φ S' hS' hs x
    have hx : x ∈ IntermediateField.adjoin K S' := by rw [hS']; trivial
    have : φ x ∈ (IntermediateField.adjoin K S').map φ := (IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩
    rw [IntermediateField.adjoin_map] at this
    exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨s, hs', rfl⟩; exact hs s hs') this
  have hwE : w ∈ EF := hmemE _ (Set.mem_insert_of_mem _ ⟨Fin.natAdd _ 0, by simp [tΩ, Fin.append_right]⟩)
  have hφ₁E : ∀ x, φ₁ x ∈ EF := hφE φ₁ _ ch₁.adjoin_eq_top (by
    rintro s (rfl | ⟨i, rfl⟩)
    · exact hmemE _ (Set.mem_insert _ _)
    · exact hmemE _ (Set.mem_insert_of_mem _ ⟨Fin.castAdd 1 (Fin.castAdd ch₂.r i), by simp [tΩ, Fin.append_left]⟩))
  have hφ₂E : ∀ x, φ₂ x ∈ EF := hφE φ₂ _ ch₂.adjoin_eq_top (by
    rintro s (rfl | ⟨j, rfl⟩)
    · have : φ₂ ch₂.g = w * φ₁ ch₁.g := by rw [hw, div_mul_cancel₀ _ hg₁0]
      rw [this]; exact EF.mul_mem hwE (hmemE _ (Set.mem_insert _ _))
    · exact hmemE _ (Set.mem_insert_of_mem _ ⟨Fin.castAdd 1 (Fin.natAdd ch₁.r j), by
        simp [tΩ, Fin.append_left, Fin.append_right]⟩))
  let ι₁ : L₁ →ₐ[K] EF :=
    { toFun := fun x => ⟨φ₁ x, hφ₁E x⟩
      map_one' := Subtype.ext (map_one φ₁)
      map_mul' := fun x y => Subtype.ext (map_mul φ₁ x y)
      map_zero' := Subtype.ext (map_zero φ₁)
      map_add' := fun x y => Subtype.ext (map_add φ₁ x y)
      commutes' := fun a => Subtype.ext (φ₁.commutes a) }
  let ι₂ : L₂ →ₐ[K] EF :=
    { toFun := fun x => ⟨φ₂ x, hφ₂E x⟩
      map_one' := Subtype.ext (map_one φ₂)
      map_mul' := fun x y => Subtype.ext (map_mul φ₂ x y)
      map_zero' := Subtype.ext (map_zero φ₂)
      map_add' := fun x y => Subtype.ext (map_add φ₂ x y)
      commutes' := fun a => Subtype.ext (φ₂.commutes a) }
  have : FiniteDimensional K EF := finiteDimensional_adjoin_roots (Nat.mul_pos ch₂.m_pos ch₁.m_pos) hg ht
  have : Algebra.IsAlgebraic K EF := Algebra.IsAlgebraic.of_finite K EF
  have hchg : ch.g = ι₁ ch₁.g := Subtype.ext rfl
  have hg0 : ch.g ≠ 0 := kummerChart_equationRoot_ne_zero ch
  let wE : EF := ⟨w, hwE⟩
  have hwg : wE * ch.g = ι₂ ch₂.g := Subtype.ext (by
    show w * φ₁ ch₁.g = φ₂ ch₂.g
    rw [hw, div_mul_cancel₀ _ hg₁0])
  have hwE0 : wE ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hwg
    exact (map_ne_zero ι₂).2 (kummerChart_equationRoot_ne_zero ch₂) hwg.symm
  have hwEpow : wE ^ (ch₂.m * ch₁.m) = algebraMap K EF v := Subtype.ext (by simpa using hwpow)
  have hintK : ∀ a ∈ A, IsIntegral A (algebraMap K EF a) := fun a ha => by
    have : algebraMap K EF a = algebraMap A EF ⟨a, ha⟩ := rfl
    rw [this]; exact isIntegral_algebraMap
  have hmemA' : ∀ y : EF, y ∈ ch.A' ↔ IsIntegral A y := fun y => Iff.rfl

  have hrel₁ : ∀ x, ch.δ (ι₁ x) = 1 * ι₁ (ch₁.δ x) := by
    refine derivation_compat_of_isAlgebraic ch.δ ch₁.δ ι₁ 1 (fun a => ?_)
    simp only [ch.δ_eq, ch₁.δ_eq, map_mul, map_inv₀, AlgHom.commutes, one_mul, hchg]
    rfl
  set u₂ : EF := algebraMap K EF e * wE with hu₂
  have hrel₂ : ∀ x, ch.δ (ι₂ x) = u₂ * ι₂ (ch₂.δ x) := by
    refine derivation_compat_of_isAlgebraic ch.δ ch₂.δ ι₂ u₂ (fun a => ?_)
    simp only [ch.δ_eq, ch₂.δ_eq, map_mul, map_inv₀, AlgHom.commutes, ← hwg, hu₂]
    show ch.g⁻¹ * (algebraMap K EF ch₁.l * _) = _
    rw [he, map_mul]
    field_simp
  have hι₁A : ∀ x ∈ ch₁.A', ι₁ x ∈ ch.A' := fun x hx => by
    rw [hmemA']
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion hle1).toRingHom ι₁.toRingHom
      (RingHom.ext fun a => (ι₁.commutes (a : K)).symm) ((kummerChart_mem_integralClosure_iff ch₁ x).1 hx)
  have hι₂A : ∀ x ∈ ch₂.A', ι₂ x ∈ ch.A' := fun x hx => by
    rw [hmemA']
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion hle2).toRingHom ι₂.toRingHom
      (RingHom.ext fun a => (ι₂.commutes (a : K)).symm) ((kummerChart_mem_integralClosure_iff ch₂ x).1 hx)
  have hN := Nat.mul_pos ch₂.m_pos ch₁.m_pos
  have hu₂A : u₂ ∈ ch.A' := by
    rw [hmemA']
    refine (hintK e heA).mul (IsIntegral.of_pow hN ?_)
    rw [hwEpow]; exact hintK v hvA
  have hu₂iA : u₂⁻¹ ∈ ch.A' := by
    rw [hmemA', hu₂, mul_inv, ← map_inv₀]
    refine (hintK _ heiA).mul (IsIntegral.of_pow hN ?_)
    rw [inv_pow, hwEpow, ← map_inv₀]; exact hintK _ hviA
  have hu₂0 : u₂ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 heU.2.1) hwE0
  exact ⟨EF, inferInstance, inferInstance, inferInstance, inferInstance, ch, hRA, hA1, hA2,
    ⟨ι₁, hι₁A, 1, ch.A'.one_mem, one_ne_zero, by rw [inv_one]; exact ch.A'.one_mem, hrel₁⟩,
    ⟨ι₂, hι₂A, u₂, hu₂A, hu₂0, hu₂iA, hrel₂⟩⟩

end Foliation.Curves.GlobalStep
