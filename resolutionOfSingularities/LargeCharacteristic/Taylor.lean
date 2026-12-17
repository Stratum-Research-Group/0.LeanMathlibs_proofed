import LargeCharacteristic.PBasis

namespace LargeCharacteristic

section Taylor

variable {R : Type*} [CommRing R] {ι τ : Type*}

structure IsTaylorMap (b : ι → R) (s : Set ι) (u : s → τ) (T : R →+* MvPowerSeries τ R) :
    Prop where
  constantCoeff_apply : ∀ x, MvPowerSeries.constantCoeff (T x) = x
  apply_of_mem : ∀ i (hi : i ∈ s),
    T (b i) = MvPowerSeries.C (b i) + MvPowerSeries.X (u ⟨i, hi⟩)
  apply_of_not_mem : ∀ i ∉ s, T (b i) = MvPowerSeries.C (b i)

noncomputable def taylorMap (b : ι → R) (s : Set ι) : R →+* MvPowerSeries s R := by
  classical
  exact if h : ∃ T, IsTaylorMap b s id T then h.choose else MvPowerSeries.C

theorem taylorMap_isTaylorMap {b : ι → R} {s : Set ι} (h : ∃ T, IsTaylorMap b s id T) :
    IsTaylorMap b s id (taylorMap b s) := by
  classical
  unfold taylorMap
  rw [dif_pos h]
  exact h.choose_spec

theorem isTaylorMap_C_empty (b : ι → R) (u : (∅ : Set ι) → τ) :
    IsTaylorMap b ∅ u MvPowerSeries.C where
  constantCoeff_apply x := MvPowerSeries.constantCoeff_C x
  apply_of_mem i hi := absurd hi (Set.notMem_empty i)
  apply_of_not_mem _ _ := rfl

theorem IsTaylorMap.apply_combination {p : ℕ} {b : ι → R} {s : Set ι} {u : s → τ}
    {T : R →+* MvPowerSeries τ R} (_hT : IsTaylorMap b s u T) (a : (ι →₀ ℕ) →₀ R) :
    T (PBasis.combination p b a) =
      a.sum fun μ c => T c ^ p * μ.prod fun i n => T (b i) ^ n := by
  unfold PBasis.combination PBasis.monomial
  simp [Finsupp.sum, Finsupp.prod, map_sum, map_prod, map_mul, map_pow]

end Taylor

section TayMap

variable (p : ℕ) {k k' : Type*} [Field k] [Field k'] {ζ σ ι : Type*}

structure IsTayMap (j : k →+* k') (b : ι → k) (s : Set ι)
    (θ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ)) k') : Prop where
  isPBasis : IsPBasis p b
  isPIndependent_compl : IsPIndependent p (fun i : {i // i ∉ s} => j (b i))
  apply_X : ∀ z, θ (MvPowerSeries.X z) = MvPowerSeries.X (Sum.inl z)
  exists_taylor : ∃ T : k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ)) k,
    IsTaylorMap b s (fun i => Sum.inr (Sum.inl i)) T ∧
      ∀ c, θ (MvPowerSeries.C c) = MvPowerSeries.map j (T c)

structure IsSepMap (j : k →+* k') (θ : MvPowerSeries ζ k →+* MvPowerSeries ζ k') : Prop where
  exists_pBasis : ∃ B : Set k, IsPBasis p (Subtype.val : B → k) ∧
    IsPIndependent p (fun x : B => j x)
  apply_X : ∀ z, θ (MvPowerSeries.X z) = MvPowerSeries.X z
  apply_C : ∀ c, θ (MvPowerSeries.C c) = MvPowerSeries.C (j c)

variable {p}

theorem isSepMap_map (j : k →+* k')
    (h : ∃ B : Set k, IsPBasis p (Subtype.val : B → k) ∧ IsPIndependent p (fun x : B => j x)) :
    IsSepMap p j (MvPowerSeries.map (σ := ζ) j) where
  exists_pBasis := h
  apply_X z := MvPowerSeries.map_X j z
  apply_C c := MvPowerSeries.map_C j c

theorem isSepMap_id_zmod [Fact p.Prime] :
    IsSepMap p (RingHom.id (ZMod p)) (RingHom.id (MvPowerSeries ζ (ZMod p))) where
  exists_pBasis := ⟨∅, ⟨isPIndependent_of_isEmpty (Fact.out : p.Prime).ne_zero _,
      isPGenerating_of_isEmpty (Fact.out : p.Prime).ne_zero _ fun x => ⟨x, ZMod.pow_card x⟩⟩,
    isPIndependent_of_isEmpty (Fact.out : p.Prime).ne_zero _⟩
  apply_X _ := rfl
  apply_C _ := rfl

end TayMap

end LargeCharacteristic
