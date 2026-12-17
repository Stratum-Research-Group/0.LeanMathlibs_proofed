import Foliation.Compat.Regularity.RegularLocusOpen
import Foliation.Compat.Algebra.DimensionFormula
import Foliation.Curves.LocalToGlobal.RegularParameterNotDivides

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing TensorProduct KaehlerDifferential

section Lift

variable {k O : Type u} [Field k] [CharZero k] [CommRing O] [IsRegularLocalRing O] [Algebra k O]
  [Algebra.EssFiniteType k O]

theorem free_kaehlerDifferential [IsDomain O] : Module.Free O Ω[O⁄k] := by
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  let A := Algebra.EssFiniteType.subalgebra k O
  let p : Ideal A := (maximalIdeal O).comap (algebraMap A O)
  haveI : p.IsPrime := Ideal.comap_isPrime _ _
  have hsub : Algebra.EssFiniteType.submonoid k O = p.primeCompl := by
    ext x
    show IsUnit (algebraMap A O x) ↔ algebraMap A O x ∉ maximalIdeal O
    rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
  haveI : IsLocalization.AtPrime O p := by
    show IsLocalization p.primeCompl O
    rw [← hsub]; infer_instance
  let e : Localization.AtPrime p ≃ₐ[A] O := IsLocalization.algEquiv p.primeCompl _ _
  have hreg : IsRegularLocalRing (Localization.AtPrime p) := IsRegularLocalRing.of_ringEquiv e.toRingEquiv.symm
  haveI := (Compat.Regularity.isRegularLocalRing_localization_iff_free_kaehler k A (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k) p).1 hreg
  let _ : Algebra (Localization.AtPrime p) O := e.toRingHom.toAlgebra
  have : IsScalarTower k (Localization.AtPrime p) O := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k A O, IsScalarTower.algebraMap_apply k A (Localization.AtPrime p)]
    exact (e.commutes _).symm
  let e' : Localization.AtPrime p ≃ₐ[Localization.AtPrime p] O := { e.toRingEquiv with commutes' := fun _ => rfl }
  have : Algebra.FormallyEtale (Localization.AtPrime p) O := Algebra.FormallyEtale.of_equiv e'
  exact Module.Free.of_equiv (tensorKaehlerEquivOfFormallyEtale k (Localization.AtPrime p) O)

theorem exists_dual_derivations [IsDomain O] {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → O)
    (hspan : Ideal.span (Set.range y) = maximalIdeal O) (hdim : ringKrullDim O = (Fintype.card ι : WithBot ℕ∞)) :
    ∃ d : ι → Derivation k O O, ∀ i j, d i (y j) = if j = i then 1 else 0 := by
  haveI := free_kaehlerDifferential (k := k) (O := O)
  have hy : ∀ l, y l ∈ maximalIdeal O := fun l => hspan ▸ Ideal.subset_span ⟨l, rfl⟩
  have hli := Curves.LocalToGlobal.linearIndependent_cotangent_of_regularParams y hspan hdim hy
  haveI : Algebra.EssFiniteType O (ResidueField O) := Algebra.EssFiniteType.of_surjective (Algebra.ofId O _) residue_surjective
  haveI : Algebra.EssFiniteType k (ResidueField O) := Algebra.EssFiniteType.comp k O _
  haveI : Algebra.FormallySmooth k (ResidueField O) := Algebra.FormallySmooth.of_perfectField
  have hinj := Compat.Regularity.kerCotangentToTensor_injective_of_formallySmooth k O
  let l : (ι → O) →ₗ[O] Ω[O⁄k] := Fintype.linearCombination O fun j => D k O (y j)
  have hl : Function.Injective (l.lTensor (ResidueField O)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := TensorProduct.mk_surjective O (ι → O) (ResidueField O) residue_surjective x
    have hker : RingHom.ker (algebraMap O (ResidueField O)) = maximalIdeal O := ker_residue
    have hz : ∑ j, c j * y j ∈ RingHom.ker (algebraMap O (ResidueField O)) :=
      hker ▸ Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hy j)
    have h0 : ∀ (a : O) (w : Ω[O⁄k]), a ∈ maximalIdeal O → (1 : ResidueField O) ⊗ₜ[O] (a • w) = 0 := by
      intro a w ha
      rw [← smul_tmul, _root_.Algebra.smul_def, mul_one, show algebraMap O (ResidueField O) a = 0 from
        (residue_eq_zero_iff a).2 ha, zero_tmul]
    have h1 : kerCotangentToTensor k O (ResidueField O) (Ideal.toCotangent _ ⟨_, hz⟩) = 0 := by
      rw [kerCotangentToTensor_toCotangent]
      have hx' : (1 : ResidueField O) ⊗ₜ[O] (∑ j, c j • D k O (y j)) = 0 := by
        simpa [l, Fintype.linearCombination_apply] using hx
      simp only [map_sum, Derivation.leibniz, Finset.sum_add_distrib, tmul_add]
      rw [hx', zero_add, tmul_sum]
      exact Finset.sum_eq_zero fun j _ => h0 _ _ (hy j)
    have h2 : ∑ j, c j * y j ∈ maximalIdeal O ^ 2 := by
      have : ∑ j, c j * y j ∈ RingHom.ker (algebraMap O (ResidueField O)) ^ 2 :=
        (Ideal.toCotangent_eq_zero _ _).1 (hinj (h1.trans (map_zero _).symm))
      rwa [hker] at this
    have h3 : ∑ j, residue O (c j) • (maximalIdeal O).toCotangent ⟨y j, hy j⟩ = 0 := by
      have e : ∀ j, residue O (c j) • (maximalIdeal O).toCotangent ⟨y j, hy j⟩ =
          (maximalIdeal O).toCotangent (c j • ⟨y j, hy j⟩) := fun j => by
        rw [map_smul]; exact algebraMap_smul (ResidueField O) (c j) _
      simp only [e]
      rw [← map_sum, Ideal.toCotangent_eq_zero, Submodule.coe_sum]
      exact h2
    have h4 := Fintype.linearIndependent_iff.1 hli _ h3
    show (1 : ResidueField O) ⊗ₜ[O] c = 0
    rw [pi_eq_sum_univ' c, tmul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← smul_tmul, _root_.Algebra.smul_def, mul_one, show algebraMap O (ResidueField O) (c j) = 0 from h4 j, zero_tmul]
  obtain ⟨l', hl'⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective l).2 hl
  refine ⟨fun i => ((LinearMap.proj i).comp l').compDer (D k O), fun i j => ?_⟩
  have e : D k O (y j) = l (Pi.single j 1) := by simp [l, Fintype.linearCombination_apply_single]
  show l' (D k O (y j)) i = _
  rw [e, show l' (l (Pi.single j 1)) = Pi.single j 1 from LinearMap.congr_fun hl' _, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

theorem lift_logDerivations_of_quotient [IsDomain O] {H : Type u} [CommRing H] [Algebra k H] (π : O →ₐ[k] H) (hπ : Function.Surjective π)
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : Option ι → O) (hker : ∀ x, π x = 0 → f none ∣ x)
    (h0 : π (f none) = 0) (dd : Option ι → Derivation k O O) (hdd : ∀ i j, dd i (f j) = if j = i then 1 else 0)
    (δ : Derivation k H H) (hδ : ∀ b, ∃ w, δ (π (f (some b))) = π (f (some b)) * w) :
    ∃ d : Derivation k O O, (∀ x, π (d x) = δ (π x)) ∧ d (f none) = 0 ∧ ∀ b, ∃ w, d (f (some b)) = f (some b) * w := by
  haveI := free_kaehlerDifferential (k := k) (O := O)
  let _ : Algebra O H := π.toRingHom.toAlgebra
  have : IsScalarTower k O H := IsScalarTower.of_algebraMap_eq fun c => (π.commutes c).symm
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (Algebra.linearMap O H)
    (δ.compAlgebraMap O).liftKaehlerDifferential hπ
  let d0 : Derivation k O O := h.compDer (D k O)
  have hd0 : ∀ x, π (d0 x) = δ (π x) := fun x => by
    have := LinearMap.congr_fun hh (D k O x)
    rw [Derivation.liftKaehlerDifferential_comp_D] at this
    exact this
  choose w hw using hδ
  choose w' hw' using fun b => hπ (w b)
  let tgt : Option ι → O := fun o => o.elim 0 fun b => f (some b) * w' b
  have he : ∀ o, ∃ e, d0 (f o) - tgt o = f none * e := by
    rintro (_ | b)
    · exact hker _ (by rw [map_sub, hd0, h0, map_zero]; simp [tgt])
    · exact hker _ (by rw [map_sub, hd0, hw]; simp [tgt, hw'])
  choose e he using he
  have hs : ∀ x, (∑ o, e o • dd o) x = ∑ o, e o * dd o x := fun x => by
    suffices h : ∀ s : Finset (Option ι), (∑ o ∈ s, e o • dd o) x = ∑ o ∈ s, e o * dd o x from h _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]; rfl
  have hval : ∀ o, (d0 - f none • ∑ o, e o • dd o) (f o) = tgt o := fun o => by
    rw [Derivation.sub_apply, Derivation.smul_apply, hs, smul_eq_mul]
    simp only [hdd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← he]; ring
  refine ⟨d0 - f none • ∑ o, e o • dd o, fun x => ?_, hval none, fun b => ⟨w' b, hval (some b)⟩⟩
  rw [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, map_sub, _root_.map_mul, h0, zero_mul, sub_zero, hd0]

end Lift

section Descent

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem lie_smul_derivation (V θ : Derivation k E E) (a : E) : ⁅V, a • θ⁆ = V a • θ + a • ⁅V, θ⁆ := by
  ext x
  simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.add_apply, Derivation.leibniz, smul_eq_mul]
  ring

theorem mem_of_ad_descent (O : Subalgebra k E) [IsNoetherianRing O] (Λ : Submodule O (Derivation k E E))
    (Fe : Submodule E (Derivation k E E)) (V : Derivation k E E) (hVO : ∀ x ∈ O, V x ∈ O) {u c : E} (hu : u ∈ O)
    (hc : c ∈ O) (hVu : V u = 1) (hΛ : ∀ θ ∈ Λ, ⁅V, θ⁆ ∈ Λ) (hF : ∀ θ ∈ Fe, ⁅V, θ⁆ ∈ Fe) {ι : Type*} [Fintype ι]
    (lam : Derivation k E E →ₗ[E] (ι → E)) (hk0 : ∀ θ ∈ Fe, lam θ = 0) (hk1 : ∀ θ, lam θ = 0 → θ ∈ Fe)
    (hlam : ∀ θ ∈ Λ, ∀ n, lam θ n ∈ O) (hcop : ∀ (x : E) (a b : ℕ), u ^ a * x ∈ O → c ^ b * x ∈ O → x ∈ O)
    (m : Derivation k E E) (h1 : u • m ∈ Λ ⊔ Fe.restrictScalars O) (h2 : c • m ∈ Λ ⊔ Fe.restrictScalars O) :
    m ∈ Λ ⊔ Fe.restrictScalars O := by
  classical
  set L := Λ ⊔ Fe.restrictScalars O with hL
  have hsm : ∀ {a : E}, a ∈ O → ∀ {θ}, θ ∈ L → a • θ ∈ L := fun ha θ hθ => L.smul_mem ⟨_, ha⟩ hθ
  have hLV : ∀ θ ∈ L, ⁅V, θ⁆ ∈ L := by
    intro θ hθ
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hθ
    rw [lie_add]; exact Submodule.add_mem_sup (hΛ a ha) (hF b hb)
  have hLl : ∀ θ ∈ L, ∀ n, lam θ n ∈ O := by
    intro θ hθ n
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hθ
    rw [map_add, hk0 b hb, add_zero]; exact hlam a ha n
  have hup : ∀ {g : E}, g ∈ O → ∀ {θ} {a b : ℕ}, a ≤ b → g ^ a • θ ∈ L → g ^ b • θ ∈ L := by
    intro g hg θ a b hab h
    rw [← Nat.sub_add_cancel hab, pow_add, mul_smul]; exact hsm (O.pow_mem hg _) h
  have hstep : ∀ {g : E}, g ∈ O → ∀ {θ} {a : ℕ}, g ^ a • θ ∈ L → g ^ (a + 1) • ⁅V, θ⁆ ∈ L := by
    intro g hg θ a h
    have e : g ^ (a + 1) • ⁅V, θ⁆ = g • ⁅V, g ^ a • θ⁆ - ((a : E) * V g) • (g ^ a • θ) := by
      rw [lie_smul_derivation, Derivation.leibniz_pow, _root_.smul_add, smul_smul, smul_smul, smul_smul]
      have : g * (a • g ^ (a - 1) • V g) = (a : E) * V g * g ^ a := by
        rcases a with _ | a
        · simp
        · rw [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]; ring
      rw [this, pow_succ']; abel
    rw [e]
    exact L.sub_mem (hsm hg (hLV _ h)) (hsm (O.mul_mem (natCast_mem O a) (hVO g hg)) h)
  let M : Submodule O (Derivation k E E) :=
    { carrier := {θ | (∃ a : ℕ, u ^ a • θ ∈ L) ∧ ∃ b : ℕ, c ^ b • θ ∈ L}
      add_mem' := by
        rintro x y ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨a', ha'⟩, b', hb'⟩
        refine ⟨⟨a + a', ?_⟩, b + b', ?_⟩ <;> rw [_root_.smul_add]
        · exact L.add_mem (hup hu (Nat.le_add_right _ _) ha) (hup hu (Nat.le_add_left _ _) ha')
        · exact L.add_mem (hup hc (Nat.le_add_right _ _) hb) (hup hc (Nat.le_add_left _ _) hb')
      zero_mem' := ⟨⟨0, by simp⟩, 0, by simp⟩
      smul_mem' := by
        rintro r x ⟨⟨a, ha⟩, b, hb⟩
        exact ⟨⟨a, by rw [smul_comm]; exact L.smul_mem r ha⟩, b, by rw [smul_comm]; exact L.smul_mem r hb⟩ }
  have hMV : ∀ θ ∈ M, ⁅V, θ⁆ ∈ M := fun θ ⟨⟨a, ha⟩, b, hb⟩ => ⟨⟨_, hstep hu ha⟩, _, hstep hc hb⟩
  let ψ : (ι → O) →ₗ[O] (ι → E) :=
    { toFun := fun v q => (v q : E), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hfg : (M.map (lam.restrictScalars O)).FG := by
    have hr : (LinearMap.range ψ).FG := by
      rw [← Submodule.map_top]; exact Module.Finite.fg_top.map ψ
    refine Submodule.FG.of_le hr ?_
    rintro _ ⟨θ, ⟨⟨a, ha⟩, b, hb⟩, rfl⟩
    refine ⟨fun n => ⟨lam θ n, hcop _ a b ?_ ?_⟩, rfl⟩
    · have := hLl _ ha n; rwa [map_smul] at this
    · have := hLl _ hb n; rwa [map_smul] at this
  obtain ⟨G, hG⟩ := hfg
  have hGm : ∀ v : G, ∃ θ ∈ M, lam θ = v := fun v =>
    (show (v : ι → E) ∈ M.map (lam.restrictScalars O) from hG ▸ Submodule.subset_span v.2)
  choose t ht htv using hGm
  choose a ha using fun v : G => (ht v).1
  have hall : ∀ θ ∈ M, u ^ (Finset.univ.sup a) • θ ∈ L := by
    intro θ hθ
    have hmem : lam θ ∈ Submodule.span O (G : Set (ι → E)) := hG ▸ ⟨θ, hθ, rfl⟩
    have : ∀ v ∈ Submodule.span O (G : Set (ι → E)), ∃ η, lam η = v ∧ u ^ (Finset.univ.sup a) • η ∈ L := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx => exact ⟨t ⟨x, hx⟩, htv _, hup hu (Finset.le_sup (Finset.mem_univ _)) (ha ⟨x, hx⟩)⟩
      | zero => exact ⟨0, map_zero _, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨η, e1, h1⟩ := hx
        obtain ⟨η', e2, h2⟩ := hy
        exact ⟨η + η', by rw [map_add, e1, e2], by rw [_root_.smul_add]; exact L.add_mem h1 h2⟩
      | smul r x _ hx =>
        obtain ⟨η, e1, h1⟩ := hx
        exact ⟨(r : E) • η, by rw [map_smul, e1]; rfl, by rw [smul_comm]; exact hsm r.2 h1⟩
    obtain ⟨η, e1, h1⟩ := this _ hmem
    have h3 : θ - η ∈ Fe := hk1 _ (by rw [map_sub, e1, sub_self])
    rw [show θ = η + (θ - η) by abel, _root_.smul_add]
    exact L.add_mem h1 (Submodule.mem_sup_right (Fe.smul_mem _ h3))
  have hdown : ∀ e : ℕ, (∀ θ ∈ M, u ^ e • θ ∈ L) → ∀ θ ∈ M, θ ∈ L := by
    intro e
    induction e with
    | zero => intro h θ hθ; simpa using h θ hθ
    | succ e ih =>
      intro h
      refine ih fun θ hθ => ?_
      haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
      have hne : ((e + 1 : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero e)
      have e1 : u ^ e • θ = ((e + 1 : ℕ) : E)⁻¹ • (⁅V, u ^ (e + 1) • θ⁆ - u ^ (e + 1) • ⁅V, θ⁆) := by
        rw [lie_smul_derivation, add_sub_cancel_right, Derivation.leibniz_pow, hVu, smul_smul, Nat.add_sub_cancel, smul_eq_mul,
          mul_one, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rw [e1]
      refine hsm ?_ (L.sub_mem (hLV _ (h θ hθ)) (h _ (hMV θ hθ)))
      have : ((e + 1 : ℕ) : E)⁻¹ = algebraMap k E ((e + 1 : ℕ) : k)⁻¹ := by rw [map_inv₀, map_natCast]
      rw [this]; exact O.algebraMap_mem _
  exact hdown _ hall m ⟨⟨1, by rwa [pow_one]⟩, 1, by rwa [pow_one]⟩

end Descent

end Foliation.AllRanks.Local.Slicing
