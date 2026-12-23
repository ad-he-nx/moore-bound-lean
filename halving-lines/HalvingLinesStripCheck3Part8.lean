module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk64 : stripCertificateChunkCheck30 3 stripCertificate3 16384 = true := by
  decide +kernel

theorem stripCertificate3_chunk65 : stripCertificateChunkCheck30 3 stripCertificate3 16640 = true := by
  decide +kernel

theorem stripCertificate3_chunk66 : stripCertificateChunkCheck30 3 stripCertificate3 16896 = true := by
  decide +kernel

theorem stripCertificate3_chunk67 : stripCertificateChunkCheck30 3 stripCertificate3 17152 = true := by
  decide +kernel

theorem stripCertificate3_chunk68 : stripCertificateChunkCheck30 3 stripCertificate3 17408 = true := by
  decide +kernel

theorem stripCertificate3_chunk69 : stripCertificateChunkCheck30 3 stripCertificate3 17664 = true := by
  decide +kernel

theorem stripCertificate3_chunk70 : stripCertificateChunkCheck30 3 stripCertificate3 17920 = true := by
  decide +kernel

theorem stripCertificate3_chunk71 : stripCertificateChunkCheck30 3 stripCertificate3 18176 = true := by
  decide +kernel

end HalvingLines
