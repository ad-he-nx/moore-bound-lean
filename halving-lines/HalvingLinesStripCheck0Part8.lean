module

public import HalvingLinesStripData0

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate0_chunk64 : stripCertificateChunkCheck30 0 stripCertificate0 16384 = true := by
  decide +kernel

theorem stripCertificate0_chunk65 : stripCertificateChunkCheck30 0 stripCertificate0 16640 = true := by
  decide +kernel

theorem stripCertificate0_chunk66 : stripCertificateChunkCheck30 0 stripCertificate0 16896 = true := by
  decide +kernel

theorem stripCertificate0_chunk67 : stripCertificateChunkCheck30 0 stripCertificate0 17152 = true := by
  decide +kernel

theorem stripCertificate0_chunk68 : stripCertificateChunkCheck30 0 stripCertificate0 17408 = true := by
  decide +kernel

theorem stripCertificate0_chunk69 : stripCertificateChunkCheck30 0 stripCertificate0 17664 = true := by
  decide +kernel

theorem stripCertificate0_chunk70 : stripCertificateChunkCheck30 0 stripCertificate0 17920 = true := by
  decide +kernel

theorem stripCertificate0_chunk71 : stripCertificateChunkCheck30 0 stripCertificate0 18176 = true := by
  decide +kernel

end HalvingLines
