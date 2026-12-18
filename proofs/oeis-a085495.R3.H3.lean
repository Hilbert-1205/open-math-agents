import OMAReductions.R_oeis_a085495_R3

-- Credit: @Hilbert-1205

/-! Faithful restriction to a minimal independent complex block and the scalar order bound. -/
namespace A085495
open Matrix Module Polynomial

lemma fixed_descent {n : ℕ} {ι : Type*} (A : ι → Matrix (Fin n) (Fin n) ℚ)
    {v : Fin n → ℂ} (hv : v ≠ 0)
    (fix : ∀ i, ((A i).map (algebraMap ℚ ℂ)) *ᵥ v = v) :
    ∃ w : Fin n → ℚ, w ≠ 0 ∧ ∀ i, (A i) *ᵥ w = w := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℚ hj
  refine ⟨fun k => l (v k), fun h => hl (congrFun h j), ?_⟩
  intro i
  funext k
  have h := congrArg l (congrFun (fix i) k)
  simpa only [mulVec, dotProduct, Matrix.map_apply, ← Algebra.smul_def, map_sum,
    map_smul, smul_eq_mul] using h

lemma totient_bound (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (¬ 2 ∣ n → n ≤ n.totient ^ 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n; simp
    by_cases hu : n = 1
    · subst n; simp
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd hu
    have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hz)
    have lt : m < p * m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    obtain ⟨h1,h2⟩ := ih m lt
    by_cases two : p = 2
    · subst p
      refine ⟨?_,fun h => (h (dvd_mul_right _ _)).elim⟩
      by_cases even : 2 ∣ m
      · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two even]; nlinarith
      · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two even]
        simpa using Nat.mul_le_mul_left 2 (h2 even)
    have ple : p ≤ p.totient ^ 2 := by
      rw [Nat.totient_prime hp]
      have h : 3 ≤ p := by have := hp.two_le; omega
      nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]
    have lower := Nat.pow_le_pow_left (Nat.totient_super_multiplicative p m) 2
    rw [mul_pow] at lower
    constructor
    · calc
        _ ≤ p.totient^2 * (2 * m.totient^2) := Nat.mul_le_mul ple h1
        _ ≤ _ := by nlinarith
    · intro h
      exact (Nat.mul_le_mul ple (h2 (fun u => h (dvd_mul_of_dvd_right u p)))).trans lower

lemma scalar_order {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (c : ℂ) (hc : 0 < orderOf c) {v : Fin n → ℂ} (hv : v ≠ 0)
    (he : (A.map (algebraMap ℚ ℂ)) *ᵥ v = c • v) : orderOf c ≤ 2 * n^2 := by
  have eig : Module.End.HasEigenvalue (A.map (algebraMap ℚ ℂ)).mulVecLin c := by
    change Module.End.eigenspace (A.map (algebraMap ℚ ℂ)).mulVecLin c ≠ ⊥
    intro bad
    have e : v ∈ Module.End.eigenspace (A.map (algebraMap ℚ ℂ)).mulVecLin c :=
      Module.End.mem_eigenspace_iff.mpr he
    rw [bad] at e
    exact hv e
  have root := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp eig
  rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_map, Polynomial.IsRoot.def,
    ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at root
  have dvd := minpoly.dvd ℚ c root
  have : NeZero (orderOf c) := ⟨hc.ne'⟩
  rw [← (IsPrimitiveRoot.orderOf c).minpoly_eq_cyclotomic_of_irreducible
    (cyclotomic.irreducible_rat hc)] at dvd
  have h := Polynomial.natDegree_le_of_dvd dvd A.charpoly_monic.ne_zero
  rw [Polynomial.natDegree_cyclotomic, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  exact (totient_bound _).1.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2))

lemma scalar_on_block {d : ℕ} (hd : 0 < d) (P : Subgroup (GL (Fin d) ℂ))
    (irr : ∀ W : Submodule ℂ (Fin d → ℂ), W ≠ ⊥ →
      (∀ g : P, W.map g.val.val.mulVecLin ≤ W) → W = ⊤)
    {x : P} (hx : x ∈ Subgroup.center P) :
    ∃ c : ℂ, ∀ w : Fin d → ℂ, x.val.val *ᵥ w = c • w := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue x.val.val.mulVecLin
  have eq := irr (Module.End.eigenspace x.val.val.mulVecLin c) hc (by
    intro g
    rintro _ ⟨w,hw,rfl⟩
    have hw' : x.val.val *ᵥ w = c • w := Module.End.mem_eigenspace_iff.mp hw
    apply Module.End.mem_eigenspace_iff.mpr
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    have comm : g.val.val * x.val.val = x.val.val * g.val.val :=
      congrArg (fun u : P => u.val.val) (Subgroup.mem_center_iff.mp hx g)
    rw [mulVec_mulVec, ← comm, ← mulVec_mulVec, hw', mulVec_smul])
  refine ⟨c, fun w => ?_⟩
  have h : w ∈ Module.End.eigenspace x.val.val.mulVecLin c := by rw [eq]; exact Submodule.mem_top
  exact Module.End.mem_eigenspace_iff.mp h

lemma all_space_order {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℚ)
    (c : ℂ) (hc : 0 < orderOf c)
    (h : ∀ v, (A.map (algebraMap ℚ ℂ)) *ᵥ v = c • v) : orderOf c ≤ 2 := by
  let i : Fin n := ⟨0,hn⟩
  have e := congrFun (h (Pi.single i 1)) i
  have eq : algebraMap ℚ ℂ (A i i) = c := by simpa using e
  let B : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => A i i
  have t := scalar_order B c hc (v := fun _ => 1) (by
    intro E
    exact one_ne_zero (congrFun E 0)) (by
      ext j
      simp [B,mulVec,dotProduct,eq])
  simpa using t

lemma kernel_bound {n d t : ℕ} (hn : 0 < n) (hd : 0 < d)
    (G : Subgroup (GL (Fin n) ℚ)) [Finite G]
    (fixed : ∀ N : Subgroup G, N.Normal → ∀ L : Subgroup N, L.Normal →
      ∀ v : Fin n → ℚ, v ≠ 0 → (∀ x : L, x.val.val.val.val.mulVec v = v) → L = ⊥)
    (P : Subgroup (GL (Fin d) ℂ)) [Finite P]
    (irr : ∀ W : Submodule ℂ (Fin d → ℂ), W ≠ ⊥ →
      (∀ g : P, W.map g.val.val.mulVecLin ≤ W) → W = ⊤)
    (N : Subgroup G) [N.Normal] (idx : N.index ≤ t.factorial)
    (f : N →* P) (i : (Fin d → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (inj : Function.Injective i)
    (act : ∀ x : N, ∀ w, (x.val.val.val.map (algebraMap ℚ ℂ)) *ᵥ i w =
        i ((f x).val.val *ᵥ w)) :
    ∃ z : ℕ, z ≤ 2*n^2 ∧ (d = n → z ≤ 2) ∧
      Nat.card G ≤ t.factorial * z * (Subgroup.center P).index := by
  let w : Fin d → ℂ := fun _ => 1
  have nw : w ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0,hd⟩)
  have ni : i w ≠ 0 := fun h => nw (inj (h.trans (map_zero i).symm))
  have fi : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    obtain ⟨v,hv,hfix⟩ := fixed_descent (fun x : f.ker => x.val.val.val.val) ni
      (fun x => by
        rw [act]
        have e : f x.val = 1 := x.property
        rw [e]
        change i ((1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ w) = i w
        rw [one_mulVec])
    exact fixed N inferInstance f.ker inferInstance v hv hfix
  let q := (QuotientGroup.mk' (Subgroup.center P)).comp f
  let C := q.ker
  have central (x : C) : f x.val ∈ Subgroup.center P :=
    QuotientGroup.eq_one_iff _ |>.mp x.property
  choose μ hμ using fun x : C => scalar_on_block hd P irr (central x)
  have cancel {a b : ℂ} (h : a • w = b • w) : a = b := by
    simpa [w] using congrFun h ⟨0,hd⟩
  let χ : C →* ℂ := {
    toFun := μ
    map_one' := by
      apply cancel
      rw [← hμ, one_smul]
      simp
    map_mul' := by
      intro x y
      apply cancel
      rw [← hμ, mul_smul]
      change (f (x.val*y.val)).val.val *ᵥ w = _
      rw [map_mul]
      change ((f x.val).val.val * (f y.val).val.val) *ᵥ w = _
      rw [← mulVec_mulVec, hμ, hμ] }
  have chi : Function.Injective χ := by
    intro x y e
    change μ x = μ y at e
    apply Subtype.ext
    apply fi
    apply Subtype.ext
    apply Units.ext
    apply Matrix.mulVec_injective
    funext u
    rw [hμ,hμ,e]
  have cyc := isCyclic_of_injective_ringHom χ chi
  obtain ⟨x,hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp cyc
  have ox : orderOf (χ x) = Nat.card C := (orderOf_injective χ chi x).trans hx
  have pos : 0 < orderOf (χ x) := ox.symm ▸ Nat.card_pos
  let A := x.val.val.val.val
  have he (u) : (A.map (algebraMap ℚ ℂ)) *ᵥ i u = χ x • i u := by
    unfold A
    rw [act, hμ, map_smul]
    rfl
  refine ⟨Nat.card C, ox ▸ scalar_order A (χ x) pos ni (he w), ?_, ?_⟩
  · intro e
    have hs : Function.Surjective i :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [e]) (f := i)).mp inj
    rw [← ox]
    exact all_space_order hn A (χ x) pos (fun v => by obtain ⟨u,rfl⟩ := hs v; exact he u)
  · have hq : C.index ≤ (Subgroup.center P).index := by
      rw [show C = q.ker by rfl, Subgroup.index_ker, Subgroup.index_eq_card]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    calc
      Nat.card G = N.index * Nat.card N := N.index_mul_card.symm
      _ = N.index * (C.index * Nat.card C) := by rw [C.index_mul_card]
      _ ≤ t.factorial * ((Subgroup.center P).index * Nat.card C) :=
        Nat.mul_le_mul idx (Nat.mul_le_mul_right _ hq)
      _ = _ := by ring



section Blocks

variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
variable (R : Γ →* (V ≃ₗ[ℂ] V))

noncomputable def shift (g : Γ) : Submodule ℂ V ≃o Submodule ℂ V :=
  Submodule.orderIsoMapComap (R g)

lemma shift_mul (g h : Γ) (W : Submodule ℂ V) :
    shift R (g*h) W = shift R g (shift R h W) := by
  change W.map (R (g*h)).toLinearMap = (W.map (R h).toLinearMap).map (R g).toLinearMap
  rw [map_mul, ← Submodule.map_comp]
  rfl

@[simp] lemma shift_one (W : Submodule ℂ V) : shift R 1 W = W := by
  change W.map (R 1).toLinearMap = W
  rw [map_one]
  exact Submodule.map_id W

def translates (W : Submodule ℂ V) := Set.range fun g => shift R g W

def freeBlock (W : Submodule ℂ V) : Prop :=
  W ≠ ⊥ ∧ Disjoint W (sSup (translates R W \ {W}))

lemma const_free (W : Submodule ℂ V) (ne : W ≠ ⊥)
    (stable : ∀ g, shift R g W = W) : freeBlock R W := by
  refine ⟨ne, ?_⟩
  have em : translates R W \ {W} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨⟨g,rfl⟩,h⟩
    exact h (stable g)
  simp [em]

lemma all_disjoint {W : Submodule ℂ V} (hw : freeBlock R W)
    {T : Submodule ℂ V} (ht : T ∈ translates R W) :
    Disjoint T (sSup (translates R W \ {T})) := by
  obtain ⟨g,rfl⟩ := ht
  have h : Disjoint (shift R g W) (shift R g (sSup (translates R W \ {W}))) :=
    Submodule.disjoint_map (R g).injective hw.2
  apply h.mono_right
  apply sSup_le
  rintro _ ⟨⟨k,rfl⟩,ne⟩
  have eq : shift R g (shift R (g⁻¹*k) W) = shift R k W := by rw [← shift_mul, mul_inv_cancel_left]
  change shift R k W ≤ _
  rw [← eq]
  apply (shift R g).monotone
  apply le_sSup
  refine ⟨⟨g⁻¹*k,rfl⟩, fun bad => ne ?_⟩
  change shift R (g⁻¹*k) W = W at bad
  rw [bad] at eq
  exact eq.symm

variable [Finite Γ] [FiniteDimensional ℂ V]

lemma block_dimension {W : Submodule ℂ V} (hw : freeBlock R W) :
    finrank ℂ W * Nat.card (translates R W) ≤ finrank ℂ V := by
  classical
  have dim (s : Finset (Submodule ℂ V)) (sub : ↑s ⊆ translates R W) :
      finrank ℂ W * s.card = finrank ℂ ↥(sSup (s : Set (Submodule ℂ V))) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.coe_empty,sSup_empty]; simp
    | @insert T s hn ih =>
      have ts := sub (show T ∈ (↑(insert T s) : Set _) from Finset.mem_insert_self _ _)
      have ss : (s : Set (Submodule ℂ V)) ⊆ translates R W :=
        fun _ h => sub (Finset.mem_insert_of_mem h)
      have dis : Disjoint T (sSup (s : Set (Submodule ℂ V))) := by
        apply (all_disjoint R hw ts).mono_right
        exact sSup_le_sSup (fun X hx => ⟨ss hx, fun he => hn ((show X = T from he) ▸ hx)⟩)
      have eq : finrank ℂ W = finrank ℂ T := by
        obtain ⟨g,rfl⟩ := ts
        exact ((R g).submoduleMap W).finrank_eq
      rw [Finset.card_insert_of_notMem hn, Nat.mul_succ, ih ss, Finset.coe_insert, sSup_insert]
      have e := Submodule.finrank_sup_add_finrank_inf_eq T (sSup (s : Set (Submodule ℂ V)))
      rw [dis.eq_bot,finrank_bot,add_zero] at e
      rw [e,eq,add_comm]
  have hf : (translates R W).Finite := Set.finite_range _
  have e := dim hf.toFinset (by simp)
  rw [Set.Finite.coe_toFinset, ← Set.ncard_eq_toFinset_card _ hf] at e
  rw [Nat.card_coe_set_eq,e]
  exact Submodule.finrank_le _

lemma stable_complement (W : Submodule ℂ V) (st : ∀ g, shift R g W = W) :
    ∃ U : Submodule ℂ V, IsCompl W U ∧ ∀ g, shift R g U = U := by
  classical
  let _ := Fintype.ofFinite Γ
  have stable (g : Γ) (x : V) (h : x ∈ W) : R g x ∈ W := by
    have mem : R g x ∈ shift R g W := ⟨x,h,rfl⟩
    rwa [st] at mem
  let p : V →ₗ[ℂ] V := W.subtype.comp W.subtype.leftInverse
  have pfix (x : V) (hx : x ∈ W) : p x = x := by
    have eq := LinearMap.leftInverse_apply_of_inj W.ker_subtype (⟨x,hx⟩ : W)
    exact congrArg W.subtype eq
  let f (g : Γ) := (R g⁻¹).toLinearMap.comp (p.comp (R g).toLinearMap)
  let F := ∑ g : Γ, f g
  have val (x : V) : F x = ∑ g : Γ, R g⁻¹ (p (R g x)) := by
    simp [F,f,LinearMap.sum_apply]
  have ran (x : V) : F x ∈ W := by
    rw [val]
    exact W.sum_mem fun g _ => stable _ _ (W.subtype.leftInverse (R g x)).property
  have onW (x : V) (hx : x ∈ W) : F x = (Fintype.card Γ : ℂ) • x := by
    rw [val]
    have eq (g : Γ) : R g⁻¹ (p (R g x)) = x := by
      rw [pfix _ (stable _ _ hx), ← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    simp only [eq,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  have commute (g : Γ) (x : V) : F (R g x) = R g (F x) := by
    rw [val, val, ← Equiv.sum_comp (Equiv.mulRight g) (fun k => R k⁻¹ (p (R k x))), map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change R k⁻¹ (p (R k (R g x))) = R g (R (k*g)⁻¹ (p (R (k*g) x)))
    rw [← LinearEquiv.mul_apply (R g), ← map_mul, _root_.mul_inv_rev, mul_inv_cancel_left, map_mul,
      LinearEquiv.mul_apply]
  let r := (Fintype.card Γ : ℂ)⁻¹ • F.codRestrict W ran
  have hproj : ∀ x : W, r x = x := by
    intro x
    apply Subtype.ext
    change (Fintype.card Γ : ℂ)⁻¹ • F x = x.val
    rw [onW _ x.property, inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]
  have hker : LinearMap.ker r = LinearMap.ker F := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← Subtype.val_inj]
    change (Fintype.card Γ : ℂ)⁻¹ • F x = (0 : V) ↔ _
    simp [Fintype.card_ne_zero]
  refine ⟨LinearMap.ker F, hker ▸ LinearMap.isCompl_of_proj hproj, fun g => ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq _ ((R g).submoduleMap _).finrank_eq.symm
  rintro _ ⟨x,hx,rfl⟩
  change F (R g x) = 0
  rw [commute, show F x = 0 from hx, map_zero]

lemma minimal_block [Nontrivial V] : ∃ W : Submodule ℂ V, freeBlock R W ∧
    (∀ U, freeBlock R U → finrank ℂ W ≤ finrank ℂ U) ∧
    (finrank ℂ W = finrank ℂ V ∨ 2 * finrank ℂ W ≤ finrank ℂ V) := by
  classical
  have ex : ∃ n : ℕ, ∃ W, freeBlock R W ∧ finrank ℂ W = n :=
    ⟨_,⊤,const_free R ⊤ top_ne_bot (fun g => (shift R g).map_top),rfl⟩
  obtain ⟨W,hw,eq⟩ := Nat.find_spec ex
  have least : ∀ U, freeBlock R U → finrank ℂ W ≤ finrank ℂ U :=
    fun U h => eq.symm ▸ Nat.find_min' ex ⟨U,h,rfl⟩
  refine ⟨W,hw,least,?_⟩
  by_cases isTop : W = ⊤
  · left; rw [isTop,finrank_top]
  right
  by_cases st : ∀ g, shift R g W = W
  · obtain ⟨U,c,hu⟩ := stable_complement R W st
    have u : U ≠ ⊥ := by
      intro e
      exact isTop (by simpa [e] using c.codisjoint.eq_top)
    have lower := least U (const_free R _ u hu)
    have dim := Submodule.finrank_add_eq_of_isCompl c
    omega
  push Not at st
  obtain ⟨g,h⟩ := st
  have dis : Disjoint W (shift R g W) := by
    apply hw.2.mono_right
    apply le_sSup
    exact ⟨⟨g,rfl⟩,h⟩
  have dim := Submodule.finrank_add_finrank_le_of_disjoint dis
  have same : finrank ℂ W = finrank ℂ (shift R g W) := ((R g).submoduleMap _).finrank_eq
  omega

end Blocks

section Stabilizer

variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
variable (R : Γ →* (V ≃ₗ[ℂ] V)) (W : Submodule ℂ V)

def blockStab : Subgroup Γ where
  carrier := {g | shift R g W = W}
  one_mem' := shift_one R W
  mul_mem' := by
    intro g k hg hk
    change shift R (g*k) W = W
    rw [shift_mul, show shift R k W = W from hk]
    exact hg
  inv_mem' := by
    intro g hg
    change shift R g⁻¹ W = W
    calc
      _ = shift R g⁻¹ (shift R g W) := congrArg _ (show shift R g W = W from hg).symm
      _ = _ := by rw [← shift_mul, inv_mul_cancel, shift_one]

lemma orbit_kernel [Finite Γ] :
    ∃ N : Subgroup Γ, N.Normal ∧ N ≤ blockStab R W ∧
      N.index ≤ (Nat.card (translates R W)).factorial := by
  let T := translates R W
  have : Finite T := Set.finite_range _
  have closed (g : Γ) (X : T) : shift R g X.val ∈ T := by
    obtain ⟨X,⟨k,rfl⟩⟩ := X
    exact ⟨g*k,shift_mul R g k W⟩
  let θ : Γ →* Equiv.Perm T := {
    toFun := fun g => {
      toFun := fun X => ⟨_,closed g X⟩
      invFun := fun X => ⟨_,closed g⁻¹ X⟩
      left_inv := by
        intro X
        apply Subtype.ext
        change shift R g⁻¹ (shift R g X.val) = X.val
        rw [← shift_mul,inv_mul_cancel,shift_one]
      right_inv := by
        intro X
        apply Subtype.ext
        change shift R g (shift R g⁻¹ X.val) = X.val
        rw [← shift_mul,mul_inv_cancel,shift_one] }
    map_one' := by
      apply Equiv.ext
      intro X
      exact Subtype.ext (shift_one R X.val)
    map_mul' := by
      intro g k
      apply Equiv.ext
      intro X
      exact Subtype.ext (shift_mul R g k X.val) }
  refine ⟨θ.ker,inferInstance,?_,?_⟩
  · intro g hg
    let X : T := ⟨W,1,shift_one R W⟩
    exact congrArg (fun e : Equiv.Perm T => (e X).val) (show θ g = 1 from hg)
  · rw [Subgroup.index_ker, ← Nat.card_perm]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

noncomputable def matEquiv (d : ℕ) :
    GL (Fin d) ℂ ≃* ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

lemma block_rep {d : ℕ} (e : (Fin d → ℂ) ≃ₗ[ℂ] W) :
    ∃ f : blockStab R W →* GL (Fin d) ℂ, ∀ g : blockStab R W, ∀ u,
      R g.val (e u).val = (e ((f g).val *ᵥ u)).val := by
  let B (g : blockStab R W) := (R g.val).ofSubmodules W W g.property
  let D (g : blockStab R W) := (e.trans (B g)).trans e.symm
  have act (g : blockStab R W) (u) : R g.val (e u).val = (e (D g u)).val := by
    simp only [D,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    rfl
  let H : blockStab R W →* ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) := {
    toFun := D
    map_one' := by
      apply LinearEquiv.ext
      intro x
      apply e.injective
      apply Subtype.ext
      change (e (D 1 x)).val = (e x).val
      rw [← act, Subgroup.coe_one, map_one]
      rfl
    map_mul' := by
      intro g h
      apply LinearEquiv.ext
      intro x
      apply e.injective
      apply Subtype.ext
      change (e (D (g*h) x)).val = (e (D g (D h x))).val
      rw [← act, ← act, ← act, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply] }
  refine ⟨(matEquiv d).symm.toMonoidHom.comp H,fun g u => ?_⟩
  change R g.val (e u).val = (e ((matEquiv d) ((matEquiv d).symm (H g)) u)).val
  rw [MulEquiv.apply_symm_apply]
  exact act g u

lemma refine_block [FiniteDimensional ℂ V] {d : ℕ}
    (hw : freeBlock R W)
    (least : ∀ U, freeBlock R U → finrank ℂ W ≤ finrank ℂ U)
    (i : (Fin d → ℂ) →ₗ[ℂ] V) (inj : Function.Injective i)
    (top : (⊤ : Submodule ℂ (Fin d → ℂ)).map i = W)
    (f : blockStab R W →* GL (Fin d) ℂ)
    (act : ∀ g : blockStab R W, ∀ u, R g.val (i u) = i ((f g).val *ᵥ u))
    (S : Set (Submodule ℂ (Fin d → ℂ))) (hne : S.Nonempty)
    (ind : ∀ U ∈ S, U ≠ ⊥ ∧ Disjoint U (sSup (S \ {U})))
    (stable : ∀ g : f.range, ∀ U ∈ S, U.map g.val.val.mulVecLin ∈ S) : S = {⊤} := by
  have every (U : Submodule ℂ (Fin d → ℂ)) (hu : U ∈ S) : U = ⊤ := by
    let X := U.map i
    let Y := (sSup (S \ {U})).map i
    have sub (T : Submodule ℂ (Fin d → ℂ)) : T.map i ≤ W := by
      rw [← top]
      exact Submodule.map_mono le_top
    have xy : Disjoint X Y := Submodule.disjoint_map inj (ind U hu).2
    have small : freeBlock R X := by
      constructor
      · intro hz
        exact (ind U hu).1 (Submodule.map_injective_of_injective inj (hz.trans (Submodule.map_bot i).symm))
      have big := xy.disjoint_sup_right_of_disjoint_sup_left
        (hw.2.mono_left (sup_le (sub _) (sub _)))
      apply big.mono_right
      apply sSup_le
      rintro _ ⟨⟨k,rfl⟩,ne⟩
      change shift R k X ≤ _
      by_cases hk : shift R k W = W
      · apply le_sup_of_le_left
        let g : blockStab R W := ⟨k,hk⟩
        let T := U.map (f g).val.mulVecLin
        have hT : T ∈ S := stable ⟨f g,g,rfl⟩ U hu
        have map_eq : shift R k X = T.map i := by
          change (U.map i).map (R k).toLinearMap = (U.map (f g).val.mulVecLin).map i
          rw [← Submodule.map_comp,← Submodule.map_comp]
          have link : (R k).toLinearMap.comp i = i.comp (f g).val.mulVecLin :=
            LinearMap.ext (act g)
          rw [link]
        rw [map_eq]
        apply Submodule.map_mono
        apply le_sSup
        refine ⟨hT, fun a => ne ?_⟩
        change shift R k X = X
        rw [map_eq, show T = U from a]
      · apply le_sup_of_le_right
        apply le_trans ((shift R k).monotone (show X ≤ W from sub U))
        apply le_sSup
        exact ⟨⟨k,rfl⟩,hk⟩
    have eq := Submodule.eq_of_le_of_finrank_eq (sub U)
      (le_antisymm (Submodule.finrank_mono (sub U)) (least _ small))
    exact Submodule.map_injective_of_injective inj (eq.trans top.symm)
  obtain ⟨U,hU⟩ := hne
  apply Set.eq_singleton_iff_unique_mem.mpr
  exact ⟨(every U hU) ▸ hU, every⟩

end Stabilizer

end A085495

open A085495 Matrix Module

theorem OMA.solution : OMA.R_oeis_a085495_R3.H3 := by
  intro n hn G fg fixed
  let : NeZero n := ⟨by omega⟩
  let R : G →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :=
    (matEquiv n).toMonoidHom.comp ((Matrix.GeneralLinearGroup.map
      (algebraMap ℚ ℂ)).comp G.subtype)
  obtain ⟨W,hw,least,half⟩ := minimal_block R
  let d := finrank ℂ W
  have hd : 0 < d := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hw.1)
  let e : (Fin d → ℂ) ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq _ _ (by simp [d])
  let i : (Fin d → ℂ) →ₗ[ℂ] (Fin n → ℂ) := W.subtype.comp e.toLinearMap
  have inj : Function.Injective i := Subtype.val_injective.comp e.injective
  have top : (⊤ : Submodule ℂ (Fin d → ℂ)).map i = W := by
    unfold i
    rw [Submodule.map_comp, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective,
      Submodule.map_subtype_top]
  obtain ⟨f,act⟩ := block_rep R W e
  have prim := refine_block R W hw least i inj top f act
  have irr (Y : Submodule ℂ (Fin d → ℂ)) (hy : Y ≠ ⊥)
      (st : ∀ g : f.range, Y.map g.val.val.mulVecLin ≤ Y) : Y = ⊤ := by
    have eq : ({Y} : Set (Submodule ℂ (Fin d → ℂ))) = {⊤} := by
      apply prim _ (Set.singleton_nonempty _)
      · intro Z hZ
        obtain rfl := (show Y = Z from (Set.mem_singleton_iff.mp hZ).symm)
        simp [hy]
      · intro g Z hZ
        have hEq : Z = Y := hZ
        subst Z
        apply Set.mem_singleton_iff.mpr
        apply Submodule.eq_of_le_of_finrank_eq (st g)
        exact ((matEquiv d g.val).submoduleMap Y).finrank_eq.symm
    exact Set.singleton_injective eq
  obtain ⟨N,normal,sub,idx⟩ := orbit_kernel R W
  let res : N →* f.range := f.rangeRestrict.comp (Subgroup.inclusion sub)
  have fP : Finite f.range := Set.finite_range f
  obtain ⟨z,sz,whole,ord⟩ := kernel_bound (by omega) hd G fixed f.range irr N idx res i inj
    (fun x u => act (Subgroup.inclusion sub x) u)
  let t := Nat.card (translates R W)
  have ft : Finite (translates R W) := Set.finite_range _
  have ne : Nonempty (translates R W) := ⟨⟨W,1,shift_one R W⟩⟩
  refine ⟨d,t,z,hd,Nat.card_pos,?_,?_,sz,whole,f.range,fP,prim,ord⟩
  · simpa only [finrank_pi, Fintype.card_fin] using block_dimension R hw
  · simpa only [finrank_pi, Fintype.card_fin] using half
