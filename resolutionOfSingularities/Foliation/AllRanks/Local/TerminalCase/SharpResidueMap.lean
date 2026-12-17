import Foliation.AllRanks.Local.TerminalCase.BridgeToTerminalData
import Foliation.AllRanks.Local.TowerCharts.IntegralityOverBase
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

universe u

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open IsLocalRing Statement.RationalCharts Slicing LieAlgebroid

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem mem_O_iff_frac (hV : D.IsValidWithoutGoodOrDensity n ρ) (z : E) :
    z ∈ D.localRing ↔ ∃ a b : D.A, b ∉ D.supportPrime ∧ z = (a : E) / (b : E) :=
  mem_localizationAt_iff D.A D.supportPrime hV.supportPrime_isPrime z

theorem rho_eq_zero_iff_mem_pT (hV : D.IsValidWithoutGoodOrDensity n ρ) {a : D.A} : D.ρ a = 0 ↔ a ∈ D.supportPrime := by
  rw [← hV.ker_ρ]; rfl

theorem rho_ne_zero_of_not_mem_pT (hV : D.IsValidWithoutGoodOrDensity n ρ) {b : D.A} (hb : b ∉ D.supportPrime) : D.ρ b ≠ 0 :=
  fun h => hb ((rho_eq_zero_iff_mem_pT hV).1 h)

theorem coe_ne_zero_of_not_mem_pT (hV : D.IsValidWithoutGoodOrDensity n ρ) {b : D.A} (hb : b ∉ D.supportPrime) : (b : E) ≠ 0 :=
  coe_ne_zero_of_not_mem_prime D.A D.supportPrime hV.supportPrime_isPrime hb

theorem frac_mem_O (hV : D.IsValidWithoutGoodOrDensity n ρ) (a b : D.A) (hb : b ∉ D.supportPrime) : (a : E) / (b : E) ∈ D.localRing :=
  (mem_O_iff_frac hV _).2 ⟨a, b, hb, rfl⟩

theorem frac_mem_boundaryNormalization (hV : D.IsValidWithoutGoodOrDensity n ρ) (a b : D.A) (hb : b ∉ D.supportPrime) : (a : E) / (b : E) ∈ D.boundaryNormalization :=
  TowerCharts.mem_boundaryNormalization_of_mem_O hV (frac_mem_O hV a b hb)

theorem mem_K_of_mem_O' (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hz : z ∈ D.localRing) : z ∈ D.K := TowerCharts.mem_K_of_mem_O hV hz

theorem isIntegrallyClosed_O (hV : D.IsValidWithoutGoodOrDensity n ρ) : IsIntegrallyClosed D.localRing :=
  isIntegrallyClosed_localizationAt D.A D.supportPrime hV.supportPrime_isPrime hV.A_isIntegrallyClosed

theorem mem_O_of_integral (hV : D.IsValidWithoutGoodOrDensity n ρ) {x : E} (hxK : x ∈ D.K) (hx : IsIntegral D.localRing x) : x ∈ D.localRing := by
  let φ : D.localRing →+* D.K :=
    { toFun := fun a => ⟨a, mem_K_of_mem_O' hV a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  letI : Algebra D.localRing D.K := φ.toAlgebra
  have hinj : Function.Injective (algebraMap D.localRing D.K) := fun a b h =>
    Subtype.ext (congrArg (fun z : D.K => (z : E)) h)
  haveI : FaithfulSMul D.localRing D.K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsFractionRing D.localRing D.K := IsFractionRing.of_field D.localRing D.K (fun z => by
    obtain ⟨a, ha, b, hb, -, e⟩ := hV.K_eq_fractions (z : E) z.2
    refine ⟨⟨a, TowerCharts.mem_O_of_mem_A hV ha⟩, ⟨b, TowerCharts.mem_O_of_mem_A hV hb⟩, Subtype.ext ?_⟩
    rw [e]; rfl)
  haveI := isIntegrallyClosed_O hV
  have hxi : IsIntegral D.localRing (⟨x, hxK⟩ : D.K) := by
    obtain ⟨p, hp, hev⟩ := hx
    refine ⟨p, hp, Subtype.ext ?_⟩
    have := Polynomial.hom_eval₂ p (algebraMap D.localRing D.K) (algebraMap D.K E) ⟨x, hxK⟩
    simp only [IntermediateField.algebraMap_apply] at this
    rw [this]; convert hev using 2 <;> first | rfl | exact RingHom.ext (fun _ => rfl)
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := D.localRing) (K := D.K)).1 hxi
  have : (y : E) = x := congrArg (fun z : D.K => (z : E)) hy
  rw [← this]; exact y.2

theorem mem_O_of_mem_boundaryNormalization_of_mem_K (hV : D.IsValidWithoutGoodOrDensity n ρ) {x : E} (hx : x ∈ D.boundaryNormalization) (hxK : x ∈ D.K) : x ∈ D.localRing :=
  mem_O_of_integral hV hxK hx.1

section Loc

variable [hL : IsLocalRing D.boundaryNormalization]

theorem isInMaximalIdeal_iff {z : E} : IsInMaximalIdeal D.boundaryNormalization z ↔ ∃ hz : z ∈ D.boundaryNormalization, (⟨z, hz⟩ : D.boundaryNormalization) ∈ maximalIdeal D.boundaryNormalization := by
  constructor
  · rintro ⟨hz, hu⟩
    refine ⟨hz, ?_⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨v, hv⟩
    apply hu
    have h1 := congrArg (fun w : D.boundaryNormalization => (w : E)) v.mul_inv
    simp only [hv, Subalgebra.coe_mul, OneMemClass.coe_one] at h1
    have hz0 : z ≠ 0 := by rintro rfl; simp at h1
    refine ⟨hz, hz0, ?_⟩
    have : z⁻¹ = ((v⁻¹ : D.boundaryNormalizationˣ) : D.boundaryNormalization) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hz0, mul_comm]; exact h1
    rw [this]; exact ((v⁻¹ : D.boundaryNormalizationˣ) : D.boundaryNormalization).2
  · rintro ⟨hz, hm⟩
    refine ⟨hz, ?_⟩
    rintro ⟨-, hz0, hinv⟩
    rw [mem_maximalIdeal, mem_nonunits_iff] at hm
    apply hm
    exact ⟨⟨⟨z, hz⟩, ⟨z⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hz0), Subtype.ext (inv_mul_cancel₀ hz0)⟩, rfl⟩

theorem isInMaximalIdeal_add {z w : E} (hz : IsInMaximalIdeal D.boundaryNormalization z) (hw : IsInMaximalIdeal D.boundaryNormalization w) : IsInMaximalIdeal D.boundaryNormalization (z + w) := by
  obtain ⟨hz, hzm⟩ := isInMaximalIdeal_iff.1 hz
  obtain ⟨hw, hwm⟩ := isInMaximalIdeal_iff.1 hw
  exact isInMaximalIdeal_iff.2 ⟨D.boundaryNormalization.add_mem hz hw, (maximalIdeal D.boundaryNormalization).add_mem hzm hwm⟩

theorem isInMaximalIdeal_neg {z : E} (hz : IsInMaximalIdeal D.boundaryNormalization z) : IsInMaximalIdeal D.boundaryNormalization (-z) := by
  obtain ⟨hz, hzm⟩ := isInMaximalIdeal_iff.1 hz
  exact isInMaximalIdeal_iff.2 ⟨D.boundaryNormalization.neg_mem hz, (maximalIdeal D.boundaryNormalization).neg_mem hzm⟩

theorem isInMaximalIdeal_sub {z w : E} (hz : IsInMaximalIdeal D.boundaryNormalization z) (hw : IsInMaximalIdeal D.boundaryNormalization w) : IsInMaximalIdeal D.boundaryNormalization (z - w) := by
  rw [sub_eq_add_neg]; exact isInMaximalIdeal_add hz (isInMaximalIdeal_neg hw)

theorem isInMaximalIdeal_mul_left {z w : E} (hz : z ∈ D.boundaryNormalization) (hw : IsInMaximalIdeal D.boundaryNormalization w) : IsInMaximalIdeal D.boundaryNormalization (z * w) := by
  obtain ⟨hw, hwm⟩ := isInMaximalIdeal_iff.1 hw
  exact isInMaximalIdeal_iff.2 ⟨D.boundaryNormalization.mul_mem hz hw, (maximalIdeal D.boundaryNormalization).mul_mem_left ⟨z, hz⟩ hwm⟩

theorem isInMaximalIdeal_zero : IsInMaximalIdeal D.boundaryNormalization 0 := isInMaximalIdeal_iff.2 ⟨D.boundaryNormalization.zero_mem, (maximalIdeal D.boundaryNormalization).zero_mem⟩

theorem frac_isInMaximalIdeal_iff (hV : D.IsValidWithoutGoodOrDensity n ρ) (a b : D.A) (hb : b ∉ D.supportPrime) :
    IsInMaximalIdeal D.boundaryNormalization ((a : E) / (b : E)) ↔ a ∈ D.supportPrime := by
  constructor
  · rintro ⟨-, hu⟩
    by_contra ha
    apply hu
    refine ⟨frac_mem_boundaryNormalization hV a b hb, div_ne_zero (coe_ne_zero_of_not_mem_pT hV ha) (coe_ne_zero_of_not_mem_pT hV hb), ?_⟩
    rw [inv_div]; exact frac_mem_boundaryNormalization hV b a ha
  · intro ha
    refine ⟨frac_mem_boundaryNormalization hV a b hb, ?_⟩
    rintro ⟨-, hne, hinv⟩
    have ha0 : (a : E) ≠ 0 := fun h => hne (by rw [h, zero_div])
    rw [inv_div] at hinv
    have hK : (b : E) / (a : E) ∈ D.K := D.K.div_mem (TowerCharts.mem_K_of_mem_A hV b.2) (TowerCharts.mem_K_of_mem_A hV a.2)
    obtain ⟨c, d, hd, hcd⟩ := (mem_O_iff_frac hV _).1 (mem_O_of_mem_boundaryNormalization_of_mem_K hV hinv hK)
    have e : (b : E) * (d : E) = (a : E) * (c : E) := by
      rw [div_eq_div_iff ha0 (coe_ne_zero_of_not_mem_pT hV hd)] at hcd
      linear_combination hcd
    have hbd : b * d ∈ D.supportPrime := by
      have : b * d = a * c := Subtype.ext (by push_cast; exact e)
      rw [this]; exact D.supportPrime.mul_mem_right c ha
    rcases hV.supportPrime_isPrime.mem_or_mem hbd with h | h
    · exact hb h
    · exact hd h

theorem isResidue_frac (hV : D.IsValidWithoutGoodOrDensity n ρ) (a b : D.A) (hb : b ∉ D.supportPrime) :
    IsResidue D ((a : E) / (b : E)) (D.ρ a / D.ρ b) :=
  ⟨a, b, hb, by rw [sub_self]; exact isInMaximalIdeal_zero, rfl⟩

theorem isResidue_exists (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hz : z ∈ D.boundaryNormalization) : ∃ w, IsResidue D z w := by
  obtain ⟨hloc, hnorm⟩ := hV.isNormalized
  obtain ⟨a, haO, hm⟩ := hnorm ⟨z, hz⟩
  obtain ⟨x, y, hy, hxy⟩ := (mem_O_iff_frac hV _).1 haO
  refine ⟨D.ρ x / D.ρ y, x, y, hy, ?_, rfl⟩
  rw [← hxy]
  exact isInMaximalIdeal_iff.2 ⟨D.boundaryNormalization.sub_mem hz a.2, hm⟩

theorem isResidue_unique (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} {w w' : Ω} (h : IsResidue D z w) (h' : IsResidue D z w') : w = w' := by
  obtain ⟨a, b, hb, hm, rfl⟩ := h
  obtain ⟨a', b', hb', hm', rfl⟩ := h'
  have hd := isInMaximalIdeal_sub hm' hm
  have e1 : z - (a' : E) / (b' : E) - (z - (a : E) / (b : E)) =
      ((a * b' - a' * b : D.A) : E) / ((b * b' : D.A) : E) := by
    push_cast
    field_simp [coe_ne_zero_of_not_mem_pT hV hb, coe_ne_zero_of_not_mem_pT hV hb']
    ring
  rw [e1] at hd
  have hbb : b * b' ∉ D.supportPrime := fun h => (hV.supportPrime_isPrime.mem_or_mem h).elim hb hb'
  have hmem := (frac_isInMaximalIdeal_iff hV _ _ hbb).1 hd
  have h0 := (rho_eq_zero_iff_mem_pT hV).2 hmem
  rw [map_sub, map_mul, map_mul] at h0
  rw [div_eq_div_iff (rho_ne_zero_of_not_mem_pT hV hb) (rho_ne_zero_of_not_mem_pT hV hb')]
  linear_combination h0

theorem isResidue_add (hV : D.IsValidWithoutGoodOrDensity n ρ) {z z' : E} {w w' : Ω} (h : IsResidue D z w) (h' : IsResidue D z' w') :
    IsResidue D (z + z') (w + w') := by
  obtain ⟨a, b, hb, hm, rfl⟩ := h
  obtain ⟨a', b', hb', hm', rfl⟩ := h'
  have hbb : b * b' ∉ D.supportPrime := fun h => (hV.supportPrime_isPrime.mem_or_mem h).elim hb hb'
  refine ⟨a * b' + a' * b, b * b', hbb, ?_, ?_⟩
  · have := isInMaximalIdeal_add hm hm'
    convert this using 1
    push_cast
    field_simp [coe_ne_zero_of_not_mem_pT hV hb, coe_ne_zero_of_not_mem_pT hV hb']
    ring
  · rw [map_add, map_mul, map_mul, map_mul]
    field_simp [rho_ne_zero_of_not_mem_pT hV hb, rho_ne_zero_of_not_mem_pT hV hb']

theorem isResidue_mul (hV : D.IsValidWithoutGoodOrDensity n ρ) {z z' : E} {w w' : Ω} (hz : z ∈ D.boundaryNormalization) (h : IsResidue D z w)
    (h' : IsResidue D z' w') : IsResidue D (z * z') (w * w') := by
  obtain ⟨a, b, hb, hm, rfl⟩ := h
  obtain ⟨a', b', hb', hm', rfl⟩ := h'
  have hbb : b * b' ∉ D.supportPrime := fun h => (hV.supportPrime_isPrime.mem_or_mem h).elim hb hb'
  refine ⟨a * a', b * b', hbb, ?_, ?_⟩
  · have := isInMaximalIdeal_add (isInMaximalIdeal_mul_left hz hm') (isInMaximalIdeal_mul_left (frac_mem_boundaryNormalization hV a' b' hb') hm)
    convert this using 1
    push_cast
    field_simp [coe_ne_zero_of_not_mem_pT hV hb, coe_ne_zero_of_not_mem_pT hV hb']
    ring
  · rw [map_mul, map_mul]
    field_simp [rho_ne_zero_of_not_mem_pT hV hb, rho_ne_zero_of_not_mem_pT hV hb']

theorem isResidue_zero_iff (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} {w : Ω} (h : IsResidue D z w) :
    w = 0 ↔ IsInMaximalIdeal D.boundaryNormalization z := by
  obtain ⟨a, b, hb, hm, rfl⟩ := h
  rw [div_eq_zero_iff, or_iff_left (rho_ne_zero_of_not_mem_pT hV hb), rho_eq_zero_iff_mem_pT hV, ← frac_isInMaximalIdeal_iff hV a b hb]
  constructor
  · intro h1
    have := isInMaximalIdeal_add hm h1
    rwa [sub_add_cancel] at this
  · intro h1
    have := isInMaximalIdeal_sub h1 hm
    rwa [sub_sub_cancel] at this

theorem isResidue_algebraMap (hV : D.IsValidWithoutGoodOrDensity n ρ) (c : k) :
    IsResidue D (algebraMap k E c) (algebraMap k Ω c) := by
  have hb : (1 : D.A) ∉ D.supportPrime := fun h => hV.supportPrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have := isResidue_frac hV (algebraMap k D.A c) 1 hb
  rw [map_one, div_one, AlgHom.commutes] at this
  simpa using this

theorem isResidue_A (hV : D.IsValidWithoutGoodOrDensity n ρ) (a : D.A) : IsResidue D (a : E) (D.ρ a) := by
  have hb : (1 : D.A) ∉ D.supportPrime := fun h => hV.supportPrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have := isResidue_frac hV a 1 hb
  rwa [map_one, div_one, OneMemClass.coe_one, div_one] at this

theorem exists_frac_of_mem_KT (hV : D.IsValidWithoutGoodOrDensity n ρ) {w : Ω} (hw : w ∈ D.residueField) :
    ∃ a b : D.A, b ∉ D.supportPrime ∧ w = D.ρ a / D.ρ b := by
  have hone : (1 : D.A) ∉ D.supportPrime := fun h => hV.supportPrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  let F : IntermediateField k Ω :=
    { carrier := {w | ∃ a b : D.A, b ∉ D.supportPrime ∧ w = D.ρ a / D.ρ b}
      mul_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        refine ⟨a * c, b * d, fun h => (hV.supportPrime_isPrime.mem_or_mem h).elim hb hd, ?_⟩
        rw [map_mul, map_mul]; field_simp
      add_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        refine ⟨a * d + b * c, b * d, fun h => (hV.supportPrime_isPrime.mem_or_mem h).elim hb hd, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul]
        field_simp [rho_ne_zero_of_not_mem_pT hV hb, rho_ne_zero_of_not_mem_pT hV hd]
      algebraMap_mem' := fun c => ⟨algebraMap k D.A c, 1, hone, by rw [map_one, div_one, AlgHom.commutes]⟩
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : a ∈ D.supportPrime
        · refine ⟨0, 1, hone, ?_⟩
          rw [(rho_eq_zero_iff_mem_pT hV).2 ha]; simp
        · exact ⟨b, a, ha, by rw [inv_div]⟩ }
  have hle : D.residueField ≤ F := by
    rw [UniformizationData.residueField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨a, 1, hone, by rw [map_one, div_one]⟩
  exact hle hw

theorem rho_mem_KT (a : D.A) : D.ρ a ∈ D.residueField := IntermediateField.subset_adjoin k _ ⟨a, rfl⟩

theorem isResidue_mem_KT {z : E} {w : Ω} (h : IsResidue D z w) : w ∈ D.residueField := by
  obtain ⟨a, b, -, -, rfl⟩ := h
  exact D.residueField.div_mem (rho_mem_KT a) (rho_mem_KT b)

noncomputable def sharpResidue (D : UniformizationData k Ω E) (z : E) : Ω := by
  classical exact if h : ∃ w, IsResidue D z w then h.choose else 0

theorem sharpResidue_spec (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hz : z ∈ D.boundaryNormalization) : IsResidue D z (sharpResidue D z) := by
  classical
  have h := isResidue_exists hV hz
  unfold sharpResidue; rw [dif_pos h]; exact h.choose_spec

theorem sharpResidue_eq (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hz : z ∈ D.boundaryNormalization) {w : Ω} (h : IsResidue D z w) : sharpResidue D z = w :=
  isResidue_unique hV (sharpResidue_spec hV hz) h

theorem sharpResidue_isResidueMap (hV : D.IsValidWithoutGoodOrDensity n ρ) :
    (∀ h ∈ D.boundaryNormalization, sharpResidue D h ∈ D.residueField) ∧ (∀ a ∈ D.residueField, ∃ h ∈ D.boundaryNormalization, sharpResidue D h = a) ∧
    (∀ a ∈ D.boundaryNormalization, ∀ b ∈ D.boundaryNormalization, sharpResidue D (a + b) = sharpResidue D a + sharpResidue D b) ∧
    (∀ a ∈ D.boundaryNormalization, ∀ b ∈ D.boundaryNormalization, sharpResidue D (a * b) = sharpResidue D a * sharpResidue D b) ∧
    (∀ c : k, sharpResidue D (algebraMap k E c) = algebraMap k Ω c) ∧
    (∀ h : D.boundaryNormalization, sharpResidue D h = 0 ↔ h ∈ maximalIdeal D.boundaryNormalization) := by
  refine ⟨fun h hh => isResidue_mem_KT (sharpResidue_spec hV hh), fun a ha => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_,
    fun c => ?_, fun h => ?_⟩
  · obtain ⟨x, y, hy, rfl⟩ := exists_frac_of_mem_KT hV ha
    exact ⟨_, frac_mem_boundaryNormalization hV x y hy, sharpResidue_eq hV (frac_mem_boundaryNormalization hV x y hy) (isResidue_frac hV x y hy)⟩
  · exact sharpResidue_eq hV (D.boundaryNormalization.add_mem ha hb) (isResidue_add hV (sharpResidue_spec hV ha) (sharpResidue_spec hV hb))
  · exact sharpResidue_eq hV (D.boundaryNormalization.mul_mem ha hb) (isResidue_mul hV ha (sharpResidue_spec hV ha) (sharpResidue_spec hV hb))
  · exact sharpResidue_eq hV (D.boundaryNormalization.algebraMap_mem c) (isResidue_algebraMap hV c)
  · rw [isResidue_zero_iff hV (sharpResidue_spec hV h.2), isInMaximalIdeal_iff]
    exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨h.2, hm⟩⟩

theorem sharpResidue_coe (hV : D.IsValidWithoutGoodOrDensity n ρ) (a : D.A) : sharpResidue D (a : E) = D.ρ a :=
  sharpResidue_eq hV (TowerCharts.mem_boundaryNormalization_of_mem_O hV (TowerCharts.mem_O_of_mem_A hV a.2)) (isResidue_A hV a)

theorem sharpResidue_frac (hV : D.IsValidWithoutGoodOrDensity n ρ) (a b : D.A) (hb : b ∉ D.supportPrime) :
    sharpResidue D ((a : E) / (b : E)) = D.ρ a / D.ρ b :=
  sharpResidue_eq hV (frac_mem_boundaryNormalization hV a b hb) (isResidue_frac hV a b hb)

end Loc

end Foliation.AllRanks.Local.TerminalCase
